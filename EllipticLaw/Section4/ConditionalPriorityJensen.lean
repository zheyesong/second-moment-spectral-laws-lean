module

public import EllipticLaw.Section4.ActivePriorityMeans
public import EllipticLaw.Section4.MixedLogJensen

/-! # Jensen's inequality after conditioning a row to be active -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem active_priority_available_mean (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι)
    (hr : 0 < activityProbability P i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∑ σ, (activePriorityLaw P i).mass σ *
      ∫ u : OtherPriorities i,
        priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ (insertPriority i s u) i
        ∂priorityMeasure {j : ι // j ≠ i}) =
      (1 - s) * prioritySupportMean P δ i + s * prioritySelectedMean P δ i := by
  let w := compensatedEdgeWeights P δ
  calc
    _ = ∑ σ, ((1 - s) * ((activePriorityLaw P i).mass σ * supportWeightSum w σ i) +
        s * ((activePriorityLaw P i).mass σ * w i (σ i))) := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hσ : (activePriorityLaw P i).mass σ = 0
      · simp only [hσ, zero_mul, mul_zero, add_zero]
      · rw [priorityAvailableTotal_insert_mean w σ.support σ i hs
          (Equiv.Perm.apply_mem_support.mpr (activePriorityLaw_active P i hr σ hσ))]
        dsimp only [supportWeightSum]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl

theorem conditional_priority_log_jensen (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ)
    (i : ι) (hr : 0 < activityProbability P i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∑ σ, (activePriorityLaw P i).mass σ *
      ∫ u : OtherPriorities i,
        Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ (insertPriority i s u) i)
        ∂priorityMeasure {j : ι // j ≠ i}) ≤
      Real.log ((1 - s) * prioritySupportMean P δ i + s * prioritySelectedMean P δ i) := by
  let w := compensatedEdgeWeights P δ
  let μ := priorityMeasure {j : ι // j ≠ i}
  let T := fun u : OtherPriorities i => insertPriority i s u
  have hT : Measurable T := insertPriority_measurable i s
  have hw := compensatedEdgeWeights_nonneg P hδ
  have hmove (σ : Equiv.Perm ι) (hσ : (activePriorityLaw P i).mass σ ≠ 0) : σ i ∈ σ.support :=
    Equiv.Perm.apply_mem_support.mpr (activePriorityLaw_active P i hr σ hσ)
  have hselected (σ : Equiv.Perm ι) (hσ : (activePriorityLaw P i).mass σ ≠ 0) : 0 < w i (σ i) :=
    activePriorityLaw_selected_pos P hδ i hr σ hσ
  have hj := mixed_log_jensen μ (activePriorityLaw P i)
    (fun σ u => priorityAvailableTotal w σ.support σ (T u) i)
    (fun σ _ => priorityAvailableTotal_integrable_comp μ T hT w hw σ.support σ i)
    (fun σ hσ => log_priorityTotal_integrable_comp μ T hT w hw σ.support σ i (hmove σ hσ) (hselected σ hσ))
    (fun σ hσ => Filter.Eventually.of_forall (fun u => (hselected σ hσ).trans_le
      (selected_weight_le_priorityTotal w hw σ.support σ (T u) i (hmove σ hσ))))
  have he := active_priority_available_mean P δ i hr hs
  change (∑ σ, (activePriorityLaw P i).mass σ * ∫ u, priorityAvailableTotal w σ.support σ (T u) i ∂μ) = _ at he
  rw [he] at hj
  exact hj

end EllipticLaw.Section4
