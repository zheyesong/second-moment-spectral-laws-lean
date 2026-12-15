module

public import EllipticLaw.Section4.ActiveEdgeEntropyBound
public import EllipticLaw.Section4.FiniteMeanCauchy
public import EllipticLaw.Section4.ActualPermutationReveals

/-! # Averaging Lemma 4.7 over actual conditional permutation laws -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem mean_active_entropy_bound (ρ : FiniteLaw κ) (K : κ → FiniteLaw (Equiv.Perm ι))
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ r, ρ.mass r * (K r).entropy) ≤
      (∑ r, ρ.mass r * activeEdgeEntropy (activeEdgeMarginal (K r))) +
      2 * (Fintype.card ι : ℝ) * δ +
      Real.sqrt (∑ r, ρ.mass r * profileFrobeniusSq (activeEdgeMarginal (K r))) *
        Real.sqrt (∑ r, ρ.mass r * profileFrobeniusSq (activityCovariance (K r))) / δ ^ 2 +
      Real.sqrt (Fintype.card ι : ℝ) *
        Real.sqrt (∑ r, ρ.mass r * profileFrobeniusSq (activeEdgeMarginal (K r))) / δ := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    mul_le_mul_of_nonneg_left (permutation_entropy_active_edge_bound (K r) hδ) (ρ.nonneg r))
  have he : (∑ r, ρ.mass r * (activeEdgeEntropy (activeEdgeMarginal (K r)) +
      2 * (Fintype.card ι : ℝ) * δ +
      profileFrobeniusNorm (activeEdgeMarginal (K r)) * profileFrobeniusNorm (activityCovariance (K r)) / δ ^ 2 +
      Real.sqrt (Fintype.card ι : ℝ) * profileFrobeniusNorm (activeEdgeMarginal (K r)) / δ)) =
      (∑ r, ρ.mass r * activeEdgeEntropy (activeEdgeMarginal (K r))) +
      2 * (Fintype.card ι : ℝ) * δ +
      (∑ r, ρ.mass r * (profileFrobeniusNorm (activeEdgeMarginal (K r)) * profileFrobeniusNorm (activityCovariance (K r)))) / δ ^ 2 +
      Real.sqrt (Fintype.card ι : ℝ) * (∑ r, ρ.mass r * profileFrobeniusNorm (activeEdgeMarginal (K r))) / δ := by
    simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_mul, ρ.total, one_mul]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [he] at hh
  have hc := ρ.mean_sqrt_product_le
    (fun r => profileFrobeniusSq (activeEdgeMarginal (K r)))
    (fun r => profileFrobeniusSq (activityCovariance (K r)))
    (fun r => profileFrobeniusSq_nonneg _) (fun r => profileFrobeniusSq_nonneg _)
  have hs := ρ.mean_sqrt_le (fun r => profileFrobeniusSq (activeEdgeMarginal (K r)))
    (fun r => profileFrobeniusSq_nonneg _)
  have hc' := div_le_div_of_nonneg_right hc (sq_nonneg δ)
  have hs' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (Fintype.card ι : ℝ))) hδ.le
  change (∑ r, ρ.mass r * (profileFrobeniusNorm (activeEdgeMarginal (K r)) *
    profileFrobeniusNorm (activityCovariance (K r)))) / δ ^ 2 ≤ _ at hc'
  change Real.sqrt (Fintype.card ι : ℝ) *
    (∑ r, ρ.mass r * profileFrobeniusNorm (activeEdgeMarginal (K r))) / δ ≤ _ at hs'
  linarith

end EllipticLaw.Section4
