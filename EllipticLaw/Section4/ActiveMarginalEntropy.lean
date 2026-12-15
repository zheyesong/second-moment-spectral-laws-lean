module

public import EllipticLaw.Section4.PriorityCovarianceError

/-! # The active-edge entropy functional and its regularization error -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def activeEdgeEntropy (x : Profile ι) : ℝ :=
  -(∑ i, ∑ j, x i j * Real.log (x i j)) -
    (∑ i, (1 - ∑ j, x i j) * Real.log (1 - ∑ j, x i j)) +
    (∑ i, (∑ j, x i j) * Real.log (∑ j, x i j)) - ∑ i, ∑ j, x i j

theorem activeEdgeEntropy_marginal (P : FiniteLaw (Equiv.Perm ι)) :
    activeEdgeEntropy (activeEdgeMarginal P) =
      -(∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (activeEdgeMarginal P i j)) -
      (∑ i, (1 - activityProbability P i) * Real.log (1 - activityProbability P i)) +
      (∑ i, activityProbability P i * Real.log (activityProbability P i)) -
      ∑ i, activityProbability P i := by
  simp only [activeEdgeEntropy, activeEdgeMarginal_row_sum]

theorem compensated_edge_log_identity (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) :
    -(∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j)) =
      -(∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (activeEdgeMarginal P i j)) +
        ∑ j, activityProbability P j * Real.log (activityProbability P j + δ) := by
  have ht (i j : ι) : activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j) =
      activeEdgeMarginal P i j * Real.log (activeEdgeMarginal P i j) -
        activeEdgeMarginal P i j * Real.log (activityProbability P j + δ) := by
    by_cases hx : activeEdgeMarginal P i j = 0
    · simp only [hx, zero_mul, sub_zero]
    · unfold compensatedEdgeWeights
      rw [Real.log_div hx (by linarith [(activityProbability_mem_unit P j).1] : activityProbability P j + δ ≠ 0)]
      ring
  simp_rw [ht, Finset.sum_sub_distrib]
  have he : (∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (activityProbability P j + δ)) =
      ∑ j, activityProbability P j * Real.log (activityProbability P j + δ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, activeEdgeMarginal_column_sum]
  rw [he]
  ring

theorem weighted_log_regularization_error {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    r * Real.log (r + δ) - r * Real.log r ≤ δ := by
  by_cases hz : r = 0
  · simpa only [hz, zero_mul, sub_self] using hδ.le
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    have hd : 0 < r + δ := by linarith
    have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hp)) hr
    rw [Real.log_div hd.ne' hz] at ht
    have he : r * ((r + δ) / r - 1) = δ := by field_simp <;> ring
    rw [he] at ht
    nlinarith

theorem active_marginal_regularized_entropy_bound (P : FiniteLaw (Equiv.Perm ι))
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ i, Real.binEntropy (activityProbability P i)) -
      (∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j)) +
      (∑ i, activityProbability P i * Real.log (activityProbability P i + δ)) -
      (∑ i, activityProbability P i) ≤
        activeEdgeEntropy (activeEdgeMarginal P) + 2 * (Fintype.card ι : ℝ) * δ := by
  have hb (r : ℝ) : Real.binEntropy r = -r * Real.log r - (1 - r) * Real.log (1 - r) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    ring
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => weighted_log_regularization_error (activityProbability_mem_unit P i).1 hδ)
  rw [Finset.sum_sub_distrib] at he
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  rw [sub_eq_add_neg _ (∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (compensatedEdgeWeights P δ i j)),
    compensated_edge_log_identity P hδ, activeEdgeEntropy_marginal]
  simp only [hb, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  linarith

end EllipticLaw.Section4
