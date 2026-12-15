module

public import EllipticLaw.Section4.PriorityEntropyAveraging
public import EllipticLaw.Section4.PermutationRevealBudget

/-! # Explicit edge and joint-activity formulas for the priority means -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem activePriorityLaw_mass_recover (P : FiniteLaw (Equiv.Perm ι)) (i : ι)
    (σ : Equiv.Perm ι) : activityProbability P i * (activePriorityLaw P i).mass σ =
      if i ∈ σ.support then P.mass σ else 0 := by
  have hh := P.condition_mass_recover (permutationActivityBit i) true σ
  rw [permutationActivityBit_probability] at hh
  simpa only [activePriorityLaw, permutationActivityBit, decide_eq_true_eq,
    Equiv.Perm.mem_support] using hh

theorem activePriorityLaw_mean_recover (P : FiniteLaw (Equiv.Perm ι)) (i : ι)
    (f : Equiv.Perm ι → ℝ) :
    activityProbability P i * (∑ σ, (activePriorityLaw P i).mass σ * f σ) =
      ∑ σ, P.mass σ * (if i ∈ σ.support then f σ else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← mul_assoc, activePriorityLaw_mass_recover]
  by_cases h : i ∈ σ.support <;> simp only [h, if_true, if_false, zero_mul, mul_zero]

theorem permutation_mean_active_row (P : FiniteLaw (Equiv.Perm ι)) (i : ι) (f : ι → ℝ) :
    (∑ σ, P.mass σ * (if i ∈ σ.support then f (σ i) else 0)) =
      ∑ j, activeEdgeMarginal P i j * f j := by
  have hh := P.map_expect (fun σ => σ i) (fun j => if i = j then 0 else f j)
  have hm (j : ι) : (P.map (fun σ => σ i)).mass j = edgeMarginal P i j := rfl
  simp_rw [hm] at hh
  have he (σ : Equiv.Perm ι) : (if i = σ i then 0 else f (σ i)) =
      if i ∈ σ.support then f (σ i) else 0 := by
    by_cases h : σ i = i
    · simp [Equiv.Perm.mem_support, h]
    · simp only [Equiv.Perm.mem_support, if_neg (Ne.symm h), if_pos h]
  have hj (j : ι) : edgeMarginal P i j * (if i = j then 0 else f j) =
      activeEdgeMarginal P i j * f j := by
    by_cases h : i = j <;> simp [activeEdgeMarginal, h]
  simpa only [he, hj] using hh.symm

theorem prioritySelectedMean_edge_formula (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) :
    activityProbability P i * prioritySelectedMean P δ i =
      ∑ j, activeEdgeMarginal P i j ^ 2 / (activityProbability P j + δ) := by
  rw [prioritySelectedMean, activePriorityLaw_mean_recover, permutation_mean_active_row]
  apply Finset.sum_congr rfl
  intro j _
  change activeEdgeMarginal P i j * (activeEdgeMarginal P i j / _) = _
  ring

def jointActivityProbability (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) : ℝ :=
  (P.map (fun σ => (permutationActivityBit i σ, permutationActivityBit j σ))).mass (true, true)

theorem jointActivityProbability_indicator (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    jointActivityProbability P i j =
      ∑ σ, if i ∈ σ.support ∧ j ∈ σ.support then P.mass σ else 0 := by
  unfold jointActivityProbability
  rw [FiniteLaw.map_mass]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Prod.mk.injEq, permutationActivityBit, decide_eq_true_eq, Equiv.Perm.mem_support]

theorem jointActivityProbability_covariance (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    jointActivityProbability P i j = activityProbability P i * activityProbability P j +
      activityCovariance P i j := by
  change jointActivityProbability P i j = _ + (jointActivityProbability P i j -
    (P.map (permutationActivityBit i)).mass true * (P.map (permutationActivityBit j)).mass true)
  rw [permutationActivityBit_probability, permutationActivityBit_probability]
  ring

theorem prioritySupportMean_joint_formula (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) :
    activityProbability P i * prioritySupportMean P δ i =
      ∑ j, compensatedEdgeWeights P δ i j * jointActivityProbability P i j := by
  rw [prioritySupportMean, activePriorityLaw_mean_recover]
  have he (σ : Equiv.Perm ι) :
      (if i ∈ σ.support then supportWeightSum (compensatedEdgeWeights P δ) σ i else 0) =
        ∑ j, if i ∈ σ.support ∧ j ∈ σ.support then compensatedEdgeWeights P δ i j else 0 := by
    by_cases h : i ∈ σ.support <;> simp [h, supportWeightSum]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [jointActivityProbability_indicator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : i ∈ σ.support ∧ j ∈ σ.support <;> simp [h, mul_comm]

theorem prioritySupportMean_covariance_formula (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) :
    activityProbability P i * prioritySupportMean P δ i =
      activityProbability P i * (∑ j, activeEdgeMarginal P i j * activityProbability P j /
        (activityProbability P j + δ)) +
      ∑ j, activeEdgeMarginal P i j * activityCovariance P i j / (activityProbability P j + δ) := by
  rw [prioritySupportMean_joint_formula, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [jointActivityProbability_covariance]
  unfold compensatedEdgeWeights
  ring

theorem prioritySelectedMean_nonneg (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) : 0 ≤ prioritySelectedMean P δ i :=
  Finset.sum_nonneg (fun σ _ => mul_nonneg ((activePriorityLaw P i).nonneg σ)
    (compensatedEdgeWeights_nonneg P hδ i (σ i)))

theorem prioritySupportMean_nonneg (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) : 0 ≤ prioritySupportMean P δ i := by
  apply Finset.sum_nonneg
  intro σ _
  apply mul_nonneg ((activePriorityLaw P i).nonneg σ)
  exact Finset.sum_nonneg (fun j _ => by split_ifs; exact compensatedEdgeWeights_nonneg P hδ i j; exact le_rfl)

end EllipticLaw.Section4
