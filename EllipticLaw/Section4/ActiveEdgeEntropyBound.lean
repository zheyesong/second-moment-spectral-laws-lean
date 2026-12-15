module

public import EllipticLaw.Section4.ActiveMarginalEntropy

/-! # Lemma 4.7: entropy of active permutation edges -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The full finite entropy estimate (4.26), with the actual covariance matrix. -/
theorem permutation_entropy_active_edge_bound (P : FiniteLaw (Equiv.Perm ι))
    {δ : ℝ} (hδ : 0 < δ) :
    P.entropy ≤ activeEdgeEntropy (activeEdgeMarginal P) +
      2 * (Fintype.card ι : ℝ) * δ +
      profileFrobeniusNorm (activeEdgeMarginal P) * profileFrobeniusNorm (activityCovariance P) / δ ^ 2 +
      Real.sqrt (Fintype.card ι : ℝ) * profileFrobeniusNorm (activeEdgeMarginal P) / δ := by
  have hp := permutation_entropy_priority_means_bound P hδ
  have hc := priority_log_covariance_bound P hδ
  have hs := priority_sqrt_error_bound P hδ
  have he := active_marginal_regularized_entropy_bound P hδ
  have hid : (∑ i, activityProbability P i *
      (Real.log (prioritySupportMean P δ i + δ) - 1 +
        Real.sqrt (prioritySelectedMean P δ i / (prioritySupportMean P δ i + δ)))) =
      (∑ i, activityProbability P i * Real.log (prioritySupportMean P δ i + δ)) -
      (∑ i, activityProbability P i) +
      ∑ i, activityProbability P i * Real.sqrt
        (prioritySelectedMean P δ i / (prioritySupportMean P δ i + δ)) := by
    simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hid] at hp
  linarith

end EllipticLaw.Section4
