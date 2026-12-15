module

public import EllipticLaw.Basic

/-! # Appendix A.5: the nonnegative entropy gap used for bounded density perturbations -/

@[expose] public section

noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def entropyGap (s a : ℝ) : ℝ := s * Real.log (s / a) - s + a

theorem entropyGap_self (a : ℝ) : entropyGap a a = 0 := by
  by_cases ha : a = 0
  · simp [entropyGap, ha]
  · simp [entropyGap, ha]

theorem entropyGap_nonneg {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) : 0 ≤ entropyGap s a := by
  rcases hs.eq_or_lt with hs | hs
  · simp [← hs, entropyGap, ha.le]
  · have hh := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hs ha)) hs.le
    have he : s * (1 - (s / a)⁻¹) = s - a := by field_simp
    rw [he] at hh
    unfold entropyGap
    linarith

theorem entropyGap_quadratic_upper {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    entropyGap s a ≤ (s - a) ^ 2 / a := by
  rcases hs.eq_or_lt with hs | hs
  · rw [← hs]
    simp only [entropyGap, zero_mul, zero_sub, zero_add, sub_zero, zero_sub, neg_sq]
    field_simp
    norm_num
  · have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs ha)) hs.le
    calc
      entropyGap s a ≤ s * (s / a - 1) - s + a := by unfold entropyGap; linarith
      _ = _ := by field_simp; ring

theorem entropyGap_square_upper {r a : ℝ} (ha : 0 < a) (hr : |r| ≤ a) :
    entropyGap (r ^ 2) (a ^ 2) ≤ 4 * (|r| - a) ^ 2 := by
  have hp : (|r| + a) ^ 2 / a ^ 2 ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith [abs_nonneg r]
  calc
    _ ≤ (r ^ 2 - a ^ 2) ^ 2 / a ^ 2 := entropyGap_quadratic_upper (sq_nonneg _) (sq_pos_of_pos ha)
    _ = (|r| - a) ^ 2 * ((|r| + a) ^ 2 / a ^ 2) := by
      rw [← sq_abs r]
      field_simp
      ring
    _ ≤ (|r| - a) ^ 2 * 4 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := mul_comm _ _

theorem entropyGap_log_identity {s a : ℝ} (ha : 0 < a) :
    entropyGap s a = s * Real.log s - s * Real.log a - s + a := by
  by_cases hs : s = 0
  · simp [hs, entropyGap]
  · rw [entropyGap, Real.log_div hs ha.ne']
    ring

end EllipticLaw
