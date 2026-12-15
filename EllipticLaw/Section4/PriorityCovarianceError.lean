module

public import EllipticLaw.Section4.PriorityNormEstimates

/-! # The covariance error in the available-weight entropy estimate -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem log_tangent_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b + (a - b) / b := by
  have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hh
  have he : a / b - 1 = (a - b) / b := by field_simp <;> ring
  rw [he] at hh
  linarith

theorem prioritySupportMean_covariance_upper (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) :
    activityProbability P i * (prioritySupportMean P δ i - activityProbability P i) ≤
      ∑ j, activeEdgeMarginal P i j * activityCovariance P i j / (activityProbability P j + δ) := by
  have hb : (∑ j, activeEdgeMarginal P i j * activityProbability P j /
      (activityProbability P j + δ)) ≤ activityProbability P i := by
    rw [← activeEdgeMarginal_row_sum P i]
    apply Finset.sum_le_sum
    intro j _
    have hd : 0 < activityProbability P j + δ := by linarith [(activityProbability_mem_unit P j).1]
    apply (div_le_iff₀ hd).mpr
    nlinarith [activeEdgeMarginal_nonneg P i j]
  have hm := mul_le_mul_of_nonneg_left hb (activityProbability_mem_unit P i).1
  have he := prioritySupportMean_covariance_formula P δ i
  nlinarith

theorem priority_log_covariance_row_bound (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) :
    activityProbability P i * Real.log (prioritySupportMean P δ i + δ) ≤
      activityProbability P i * Real.log (activityProbability P i + δ) +
      (∑ j, activeEdgeMarginal P i j * activityCovariance P i j /
        (activityProbability P j + δ)) / (activityProbability P i + δ) := by
  have ha : 0 < prioritySupportMean P δ i + δ := by linarith [prioritySupportMean_nonneg P hδ i]
  have hb : 0 < activityProbability P i + δ := by linarith [(activityProbability_mem_unit P i).1]
  have ht := mul_le_mul_of_nonneg_left (log_tangent_upper ha hb) (activityProbability_mem_unit P i).1
  have hc := div_le_div_of_nonneg_right (prioritySupportMean_covariance_upper P hδ i) hb.le
  have he : activityProbability P i * ((prioritySupportMean P δ i + δ -
      (activityProbability P i + δ)) / (activityProbability P i + δ)) =
      (activityProbability P i * (prioritySupportMean P δ i - activityProbability P i)) /
        (activityProbability P i + δ) := by ring
  rw [mul_add, he] at ht
  linarith

theorem regularized_covariance_term_upper {x k r s δ : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hδ : 0 < δ) :
    (x * k / (s + δ)) / (r + δ) ≤ x * |k| / δ ^ 2 := by
  have hd : 0 < (r + δ) * (s + δ) := mul_pos (by linarith) (by linarith)
  have he : (x * k / (s + δ)) / (r + δ) = x * k / ((r + δ) * (s + δ)) := by
    rw [div_div, mul_comm (s + δ)]
  rw [he]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self k) hx) hd.le).trans
  apply div_le_div_of_nonneg_left (mul_nonneg hx (abs_nonneg k)) (sq_pos_of_pos hδ)
  nlinarith [mul_nonneg hr hs]

theorem priority_log_covariance_bound (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ) :
    (∑ i, activityProbability P i * Real.log (prioritySupportMean P δ i + δ)) ≤
      (∑ i, activityProbability P i * Real.log (activityProbability P i + δ)) +
      profileFrobeniusNorm (activeEdgeMarginal P) * profileFrobeniusNorm (activityCovariance P) / δ ^ 2 := by
  have hrow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => priority_log_covariance_row_bound P hδ i)
  rw [Finset.sum_add_distrib] at hrow
  have hc : (∑ i, (∑ j, activeEdgeMarginal P i j * activityCovariance P i j /
      (activityProbability P j + δ)) / (activityProbability P i + δ)) ≤
      profileFrobeniusNorm (activeEdgeMarginal P) * profileFrobeniusNorm (activityCovariance P) / δ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, (activeEdgeMarginal P i j * activityCovariance P i j /
          (activityProbability P j + δ)) / (activityProbability P i + δ) := by simp only [Finset.sum_div]
      _ ≤ ∑ i, ∑ j, activeEdgeMarginal P i j * |activityCovariance P i j| / δ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact regularized_covariance_term_upper (activeEdgeMarginal_nonneg P i j)
          (activityProbability_mem_unit P i).1 (activityProbability_mem_unit P j).1 hδ
      _ = (∑ i, ∑ j, activeEdgeMarginal P i j * |activityCovariance P i j|) / δ ^ 2 := by
        simp only [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (profile_abs_cauchy_schwarz _ _) (sq_nonneg δ)
  linarith

end EllipticLaw.Section4
