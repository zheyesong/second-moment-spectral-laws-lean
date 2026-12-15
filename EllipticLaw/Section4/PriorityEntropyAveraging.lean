module

public import EllipticLaw.Section4.ConditionalPriorityIntegral

/-! # The averaged available-column entropy estimate before covariance errors -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def priorityActiveLogAverage (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) (t : ι → ℝ) : ℝ :=
  ∑ σ, P.mass σ * (if i ∈ σ.support then
    Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ t i) else 0)

theorem priorityActiveLogAverage_eq (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (i : ι) (t : ι → ℝ) :
    priorityActiveLogAverage P δ i t = activityProbability P i * activePriorityLogAverage P δ i t := by
  have hc (σ : Equiv.Perm ι) : activityProbability P i * (activePriorityLaw P i).mass σ =
      if i ∈ σ.support then P.mass σ else 0 := by
    have hh := P.condition_mass_recover (permutationActivityBit i) true σ
    rw [permutationActivityBit_probability] at hh
    simpa only [activePriorityLaw, permutationActivityBit, decide_eq_true_eq, Equiv.Perm.mem_support] using hh
  unfold priorityActiveLogAverage activePriorityLogAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← mul_assoc, hc]
  by_cases h : i ∈ σ.support <;> simp only [h, if_true, if_false, zero_mul, mul_zero]

theorem priority_active_log_integrable (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) : Integrable (priorityActiveLogAverage P δ i) (priorityMeasure ι) := by
  by_cases hr : activityProbability P i = 0
  · have he : priorityActiveLogAverage P δ i = fun _ => (0 : ℝ) := by
      funext t
      rw [priorityActiveLogAverage_eq, hr, zero_mul]
    rw [he]
    exact integrable_const 0
  · have hp := lt_of_le_of_ne (activityProbability_mem_unit P i).1 (Ne.symm hr)
    have hh := (active_priority_log_integrable_comp (priorityMeasure ι) id measurable_id P hδ i hp).const_mul
      (activityProbability P i)
    change Integrable (fun t => priorityActiveLogAverage P δ i t) (priorityMeasure ι)
    simpa only [priorityActiveLogAverage_eq, id_eq] using! hh

theorem integral_priority_active_log_bound (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) :
    (∫ t, priorityActiveLogAverage P δ i t ∂priorityMeasure ι) ≤
      activityProbability P i * (Real.log (prioritySupportMean P δ i + δ) - 1 +
        Real.sqrt (prioritySelectedMean P δ i / (prioritySupportMean P δ i + δ))) := by
  have he : priorityActiveLogAverage P δ i = fun t =>
      activityProbability P i * activePriorityLogAverage P δ i t := by
    funext t
    exact priorityActiveLogAverage_eq P δ i t
  rw [he, integral_const_mul]
  by_cases hr : activityProbability P i = 0
  · simp only [hr, zero_mul, le_refl]
  · have hp := lt_of_le_of_ne (activityProbability_mem_unit P i).1 (Ne.symm hr)
    have hi := conditional_priority_log_integral_upper P hδ i hp
    have hu := integral_log_interpolation_regularized_upper (prioritySelectedMean_pos P hδ i hp)
      (prioritySelectedMean_le_supportMean P hδ i hp) hδ.le
    exact mul_le_mul_of_nonneg_left (hi.trans hu) hp.le

theorem priority_cost_sum_identity (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) (t : ι → ℝ) :
    (∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then
      Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ t i) -
        Real.log (compensatedEdgeWeights P δ i (σ i)) else 0) =
      (∑ i, priorityActiveLogAverage P δ i t) -
        ∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j) := by
  have hfirst : (∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then
      Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ t i) else 0) =
        ∑ i, priorityActiveLogAverage P δ i t := by
    simp only [priorityActiveLogAverage, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc
    _ = (∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then
        Real.log (priorityAvailableTotal (compensatedEdgeWeights P δ) σ.support σ t i) else 0) -
        ∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then Real.log (compensatedEdgeWeights P δ i (σ i)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = _ := by
      rw [hfirst, permutation_mean_active_energy P (fun i j => Real.log (compensatedEdgeWeights P δ i j))]

theorem permutation_entropy_priority_means_bound (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ) :
    P.entropy ≤ (∑ i, Real.binEntropy (activityProbability P i)) -
      (∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j)) +
      ∑ i, activityProbability P i * (Real.log (prioritySupportMean P δ i + δ) - 1 +
        Real.sqrt (prioritySelectedMean P δ i / (prioritySupportMean P δ i + δ))) := by
  let B := (∑ i, Real.binEntropy (activityProbability P i)) -
    ∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j)
  have hpoint : ∀ᵐ t ∂priorityMeasure ι, P.entropy ≤ B + ∑ i, priorityActiveLogAverage P δ i t := by
    filter_upwards [priorities_ae_injective] with t ht
    have hh := permutation_entropy_priority_bound P (compensatedEdgeWeights P δ)
      (compensatedEdgeWeights_nonneg P hδ) (compensated_selected_weight_pos P hδ) t ht
    rw [priority_cost_sum_identity] at hh
    dsimp only [B]
    linarith
  have hsum : Integrable (fun t => ∑ i, priorityActiveLogAverage P δ i t) (priorityMeasure ι) :=
    integrable_finsetSum _ (fun i _ => priority_active_log_integrable P hδ i)
  have hh := integral_mono_ae (integrable_const P.entropy) ((integrable_const B).add hsum) hpoint
  change (∫ t, P.entropy ∂priorityMeasure ι) ≤
    ∫ t, B + ∑ i, priorityActiveLogAverage P δ i t ∂priorityMeasure ι at hh
  rw [integral_add (integrable_const B) hsum, integral_finset_sum _ (fun i _ => priority_active_log_integrable P hδ i)] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => integral_priority_active_log_bound P hδ i)
  dsimp only [B] at hh
  linarith

end EllipticLaw.Section4
