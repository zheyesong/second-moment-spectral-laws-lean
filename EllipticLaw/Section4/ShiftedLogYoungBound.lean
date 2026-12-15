module

public import EllipticLaw.Section4.PermanentPressureUpper

/-! # A tunable logarithmic row bound using Young's inequality -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem complex_norm_sub_square_young (z a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖z - a‖ ^ 2 ≤ (1 + δ) * ‖z‖ ^ 2 + (1 + δ⁻¹) * ‖a‖ ^ 2 := by
  have hTriangle := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z a) 2
  have hYoung : 2 * ‖z‖ * ‖a‖ ≤ δ * ‖z‖ ^ 2 + δ⁻¹ * ‖a‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    have he : (δ⁻¹ * ‖a‖ ^ 2) * δ = ‖a‖ ^ 2 := by field_simp <;> ring
    nlinarith [sq_nonneg (δ * ‖z‖ - ‖a‖)]
  nlinarith

theorem log_sum_base_upper {b d v : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    Real.log (b + d + v) ≤ Real.log b + Real.log (1 + d / b) + v / b := by
  have hD : 0 < 1 + d / b := by positivity
  have hV : 0 < 1 + v / b := by positivity
  have he : b * (1 + d / b) * (1 + v / b) = b + d + v + d * v / b := by field_simp <;> ring
  have hProd : b + d + v ≤ b * (1 + d / b) * (1 + v / b) := by
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hd hv) hb.le)
  have hLog := Real.log_le_log (show 0 < b + d + v by positivity) hProd
  rw [Real.log_mul (mul_ne_zero hb.ne' hD.ne') hV.ne', Real.log_mul hb.ne' hD.ne'] at hLog
  have hR := Real.log_le_sub_one_of_pos hV
  linarith

theorem shifted_log_variance_young_bound (z a : ℂ) {d δ : ℝ}
    (hd : 0 ≤ d) (hδ : 0 < δ) (hz : z ≠ 0) :
    Real.log (1 + d + ‖z - a‖ ^ 2) ≤ 2 * Real.log ‖z‖ + Real.log (1 + δ) +
      Real.log (1 + d / ‖z‖ ^ 2) +
        (1 + (1 + δ⁻¹) * ‖a‖ ^ 2) / ((1 + δ) * ‖z‖ ^ 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let b := (1 + δ) * ‖z‖ ^ 2
  let v := 1 + (1 + δ⁻¹) * ‖a‖ ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hRow : 1 + d + ‖z - a‖ ^ 2 ≤ b + d + v := by
    have hh := complex_norm_sub_square_young z a hδ
    dsimp [b, v]
    linarith
  have hLog := (Real.log_le_log (show 0 < 1 + d + ‖z - a‖ ^ 2 by positivity) hRow).trans
    (log_sum_base_upper hb hd hv)
  have hDiv : d / b ≤ d / ‖z‖ ^ 2 := by
    apply div_le_div_of_nonneg_left hd (sq_pos_of_pos hn)
    dsimp [b]
    nlinarith [mul_nonneg hδ.le (sq_nonneg ‖z‖)]
  have hCorr := Real.log_le_log (show 0 < 1 + d / b by positivity) (add_le_add (le_refl 1) hDiv)
  have hLogb : Real.log b = Real.log (1 + δ) + 2 * Real.log ‖z‖ := by
    dsimp only [b]
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hn.ne'), Real.log_pow]
    norm_num
  rw [hLogb] at hLog
  change Real.log (1 + d + ‖z - a‖ ^ 2) ≤ 2 * Real.log ‖z‖ + Real.log (1 + δ) +
    Real.log (1 + d / ‖z‖ ^ 2) + v / b
  linarith

end EllipticLaw.Section4
