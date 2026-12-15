module

public import EllipticLaw.Section4.ConditionalPriorityJensen
public import EllipticLaw.Section4.LogInterpolationRegularization

/-! # Averaging the active-row log weight over all uniform priorities -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def activePriorityLogAverage (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) (t : ι → ℝ) : ℝ :=
  ∑ σ, (activePriorityLaw P i).mass σ *
    Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ t i)

theorem active_priority_log_term_integrable_comp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → ι → ℝ) (hT : Measurable T)
    (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ) (i : ι)
    (hr : 0 < activityProbability P i) (σ : Equiv.Perm ι) :
    Integrable (fun x => (activePriorityLaw P i).mass σ *
      Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ (T x) i)) μ := by
  by_cases hσ : (activePriorityLaw P i).mass σ = 0
  · simp only [hσ, zero_mul]
    exact integrable_const 0
  · exact (log_priorityTotal_integrable_comp μ T hT (compensatedEdgeWeights P δ)
      (compensatedEdgeWeights_nonneg P hδ) σ.support σ i
      (Equiv.Perm.apply_mem_support.mpr (activePriorityLaw_active P i hr σ hσ))
      (activePriorityLaw_selected_pos P hδ i hr σ hσ)).const_mul _

theorem active_priority_log_integrable_comp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → ι → ℝ) (hT : Measurable T)
    (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ) (i : ι)
    (hr : 0 < activityProbability P i) :
    Integrable (fun x => activePriorityLogAverage P δ i (T x)) μ :=
  integrable_finsetSum _ (fun σ _ => active_priority_log_term_integrable_comp μ T hT P hδ i hr σ)

theorem priority_iterated_integral (i : ι) (f : (ι → ℝ) → ℝ) (hf : Integrable f (priorityMeasure ι)) :
    (∫ t, f t ∂priorityMeasure ι) = ∫ s, ∫ u : OtherPriorities i, f (insertPriority i s u)
      ∂priorityMeasure {j : ι // j ≠ i} ∂unitPriorityMeasure := by
  have hi : Integrable (fun p : ℝ × OtherPriorities i => f (insertPriority i p.1 p.2))
      (unitPriorityMeasure.prod (priorityMeasure {j : ι // j ≠ i})) :=
    (prioritySplit_measurePreserving i).symm.integrable_comp_of_integrable hf
  rw [integral_priority_split i f hf, integral_prod _ hi]

theorem conditional_priority_log_integral_upper (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) (hr : 0 < activityProbability P i) :
    (∫ t, activePriorityLogAverage P δ i t ∂priorityMeasure ι) ≤
      ∫ s in (0 : ℝ)..1, Real.log ((1 - s) * prioritySupportMean P δ i + s * prioritySelectedMean P δ i) := by
  let G := activePriorityLogAverage P δ i
  let J : ℝ → ℝ := fun s => ∫ u : OtherPriorities i, G (insertPriority i s u)
    ∂priorityMeasure {j : ι // j ≠ i}
  let g : ℝ → ℝ := fun s => Real.log ((1 - s) * prioritySupportMean P δ i + s * prioritySelectedMean P δ i)
  have hG : Integrable G (priorityMeasure ι) :=
    active_priority_log_integrable_comp (priorityMeasure ι) id measurable_id P hδ i hr
  have hi : Integrable (fun p : ℝ × OtherPriorities i => G (insertPriority i p.1 p.2))
      (unitPriorityMeasure.prod (priorityMeasure {j : ι // j ≠ i})) :=
    (prioritySplit_measurePreserving i).symm.integrable_comp_of_integrable hG
  have hJ : Integrable J unitPriorityMeasure := hi.integral_prod_left
  have hg : Integrable g unitPriorityMeasure := by
    change IntegrableOn g (Icc (0 : ℝ) 1)
    have hc : ContinuousOn (fun s : ℝ => (1 - s) * prioritySupportMean P δ i + s * prioritySelectedMean P δ i)
        (Icc (0 : ℝ) 1) := by fun_prop
    exact (hc.log (fun s hs => (affine_log_argument_pos (prioritySelectedMean_pos P hδ i hr)
      (prioritySelectedMean_le_supportMean P hδ i hr) hs).ne')).integrableOn_Icc
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : J s ≤ g s := by
    change (∫ u : OtherPriorities i, ∑ σ, (activePriorityLaw P i).mass σ *
      Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ (insertPriority i s u) i)
      ∂priorityMeasure {j : ι // j ≠ i}) ≤ _
    rw [integral_finset_sum _ (fun σ _ => active_priority_log_term_integrable_comp
      (priorityMeasure {j : ι // j ≠ i}) (fun u => insertPriority i s u) (insertPriority_measurable i s) P hδ i hr σ)]
    simp_rw [integral_const_mul]
    exact conditional_priority_log_jensen P hδ i hr hs
  calc
    _ = ∫ s, J s ∂unitPriorityMeasure := priority_iterated_integral i G hG
    _ ≤ ∫ s, g s ∂unitPriorityMeasure := integral_mono_ae hJ hg (unitPriority_ae_mem.mono hpoint)
    _ = _ := integral_unitPriority g

end EllipticLaw.Section4
