module

public import EllipticLaw.Section4.PriorityWeightMean

/-! # The two conditional means alpha_i and beta_i in Lemma 4.7 -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def activePriorityLaw (P : FiniteLaw (Equiv.Perm ι)) (i : ι) : FiniteLaw (Equiv.Perm ι) :=
  P.condition (permutationActivityBit i) true

theorem activePriorityLaw_original_support (P : FiniteLaw (Equiv.Perm ι)) (i : ι)
    (σ : Equiv.Perm ι) (hσ : (activePriorityLaw P i).mass σ ≠ 0) : P.mass σ ≠ 0 := by
  intro hp
  exact hσ (P.condition_mass_eq_zero (permutationActivityBit i) true σ hp)

theorem activePriorityLaw_active (P : FiniteLaw (Equiv.Perm ι)) (i : ι)
    (hr : 0 < activityProbability P i) (σ : Equiv.Perm ι)
    (hσ : (activePriorityLaw P i).mass σ ≠ 0) : i ∈ σ.support := by
  have hp : 0 < (P.map (permutationActivityBit i)).mass true := by rwa [permutationActivityBit_probability]
  have hh := P.condition_support (permutationActivityBit i) true hp hσ
  simpa only [permutationActivityBit, decide_eq_true_eq, Equiv.Perm.mem_support] using hh

def supportWeightSum (w : Profile ι) (σ : Equiv.Perm ι) (i : ι) : ℝ :=
  ∑ j, if j ∈ σ.support then w i j else 0

def prioritySelectedMean (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) : ℝ :=
  ∑ σ, (activePriorityLaw P i).mass σ * compensatedEdgeWeights P δ i (σ i)

def prioritySupportMean (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) : ℝ :=
  ∑ σ, (activePriorityLaw P i).mass σ * supportWeightSum (compensatedEdgeWeights P δ) σ i

theorem activePriorityLaw_selected_pos (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ)
    (i : ι) (hr : 0 < activityProbability P i) (σ : Equiv.Perm ι)
    (hσ : (activePriorityLaw P i).mass σ ≠ 0) : 0 < compensatedEdgeWeights P δ i (σ i) :=
  compensated_selected_weight_pos P hδ σ (activePriorityLaw_original_support P i σ hσ) i
    (activePriorityLaw_active P i hr σ hσ)

theorem prioritySelectedMean_pos (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ)
    (i : ι) (hr : 0 < activityProbability P i) : 0 < prioritySelectedMean P δ i := by
  obtain ⟨σ, hσ⟩ := (activePriorityLaw P i).exists_mass_pos
  have hh := mul_pos hσ (activePriorityLaw_selected_pos P hδ i hr σ hσ.ne')
  apply hh.trans_le
  exact Finset.single_le_sum (s := Finset.univ)
    (fun τ _ => mul_nonneg ((activePriorityLaw P i).nonneg τ) (compensatedEdgeWeights_nonneg P hδ i (τ i)))
    (Finset.mem_univ σ)

theorem selected_weight_le_support_sum (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (σ : Equiv.Perm ι) (i : ι) (hi : i ∈ σ.support) : w i (σ i) ≤ supportWeightSum w σ i := by
  have hh := selected_weight_le_priorityTotal w hw σ.support σ (fun _ => 0) i
    (Equiv.Perm.apply_mem_support.mpr hi)
  simpa only [priorityAvailableTotal, supportWeightSum, le_refl, and_true] using hh

theorem prioritySelectedMean_le_supportMean (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ)
    (i : ι) (hr : 0 < activityProbability P i) : prioritySelectedMean P δ i ≤ prioritySupportMean P δ i := by
  apply Finset.sum_le_sum
  intro σ _
  by_cases hσ : (activePriorityLaw P i).mass σ = 0
  · simp only [hσ, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ ((activePriorityLaw P i).nonneg σ)
    exact selected_weight_le_support_sum (compensatedEdgeWeights P δ) (compensatedEdgeWeights_nonneg P hδ)
      σ i (activePriorityLaw_active P i hr σ hσ)

end EllipticLaw.Section4
