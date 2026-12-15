module

public import EllipticLaw.Basic

/-! # Finite event counts and their Markov bound -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def finiteEventCount (E : ι → Ω → Prop) (ω : Ω) : ℝ := by
  classical
  exact ∑ i, if E i ω then 1 else 0

def finiteEventSet (E : ι → Ω → Prop) (ω : Ω) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => E i ω)

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem finiteEventCount_nonneg (E : ι → Ω → Prop) (ω : Ω) : 0 ≤ finiteEventCount E ω := by
  classical
  unfold finiteEventCount
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem finiteEventCount_eq_card (E : ι → Ω → Prop) (ω : Ω) :
    finiteEventCount E ω = ((finiteEventSet E ω).card : ℝ) := by
  classical
  simp only [finiteEventCount, finiteEventSet, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : E i ω <;> simp [h]

theorem integral_finiteEventCount (μ : Measure Ω) [IsFiniteMeasure μ] (E : ι → Ω → Prop) :
    (∫ ω, finiteEventCount E ω ∂μ) = ∑ i, μ.real {ω | E i ω} := by
  classical
  unfold finiteEventCount
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have h := integral_indicator_one (μ := μ) (s := {ω | E i ω}) (Set.toFinite _).measurableSet
    simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using h
  · intro _ _
    exact memLp_one_iff_integrable.mp MemLp.of_discrete

theorem finiteEventCount_markov (μ : Measure Ω) [IsFiniteMeasure μ] (E : ι → Ω → Prop)
    {b : ℝ} (hb : 0 < b) :
    μ.real {ω | b ≤ finiteEventCount E ω} ≤ (∑ i, μ.real {ω | E i ω}) / b := by
  apply (le_div_iff₀ hb).mpr
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := finiteEventCount E)
    (Filter.Eventually.of_forall (finiteEventCount_nonneg E))
    (memLp_one_iff_integrable.mp MemLp.of_discrete) b
  rw [integral_finiteEventCount] at h
  simpa only [mul_comm] using h

end EllipticLaw
