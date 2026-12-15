module

public import EllipticLaw.Section4.PriorityOrderedWeights
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Independent uniform priorities with almost surely distinct values -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def unitPriorityMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance unitPriority_probability : IsProbabilityMeasure unitPriorityMeasure := by
  constructor
  simp [unitPriorityMeasure]

instance unitPriority_nullSingleton : NullSingletonClass unitPriorityMeasure := by
  unfold unitPriorityMeasure
  infer_instance

def priorityMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => unitPriorityMeasure)

instance priorityMeasure_probability (ι : Type*) [Fintype ι] : IsProbabilityMeasure (priorityMeasure ι) := by
  unfold priorityMeasure
  infer_instance

theorem unitPriority_ae_mem : ∀ᵐ t ∂unitPriorityMeasure, t ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem priorities_ae_mem {ι : Type*} [Fintype ι] :
    ∀ᵐ t ∂priorityMeasure ι, ∀ i, t i ∈ Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : ι => unitPriorityMeasure) i).quasiMeasurePreserving.ae unitPriority_ae_mem

theorem unitPriority_diagonal_null :
    (unitPriorityMeasure.prod unitPriorityMeasure) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_fst measurable_snd)
  filter_upwards [] with x
  have he : (Prod.mk x) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp only [mem_preimage, mem_setOf_eq, mem_singleton_iff, eq_comm]
  rw [he]
  exact measure_singleton x

theorem priority_ties_null {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    (priorityMeasure ι) {t | t i = t j} = 0 := by
  have hm : Measure.map (fun t : ι → ℝ => (t i, t j)) (priorityMeasure ι) =
      unitPriorityMeasure.prod unitPriorityMeasure :=
    (measurePreserving_two_evaluations (fun _ : ι => unitPriorityMeasure) i j hij).map_eq
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hh := congrArg (fun μ : Measure (ℝ × ℝ) => μ {p | p.1 = p.2}) hm
  rw [Measure.map_apply (by fun_prop) hD, unitPriority_diagonal_null] at hh
  exact hh

theorem priorities_ae_injective {ι : Type*} [Fintype ι] :
    ∀ᵐ t ∂priorityMeasure ι, Function.Injective t := by
  have hp (i j : ι) : ∀ᵐ t ∂priorityMeasure ι, i ≠ j → t i ≠ t j := by
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall (fun _ h => (h rfl).elim)
    · have hh : ∀ᵐ t ∂priorityMeasure ι, t i ≠ t j := by
        apply ae_iff.mpr
        simpa only [not_not] using priority_ties_null hij
      exact hh.mono (fun _ ht _ => ht)
  have hall : ∀ᵐ t ∂priorityMeasure ι, ∀ i j, i ≠ j → t i ≠ t j :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hp i j))
  filter_upwards [hall] with t ht
  intro i j he
  by_contra hij
  exact ht i j hij he

end EllipticLaw.Section4
