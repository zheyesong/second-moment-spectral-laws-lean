module

public import EllipticLaw.Section4.FiniteRelativeEntropy

/-! # Scalar relative-entropy estimates for diffuse probability vectors -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem mul_log_ge_neg_exp {u : ℝ} (hu : 0 ≤ u) :
    -Real.exp (-1) ≤ u * Real.log u := by
  have hh := entropyGap_nonneg hu (Real.exp_pos (-1))
  rw [entropyGap_log_identity (Real.exp_pos (-1)), Real.log_exp] at hh
  nlinarith

theorem relative_entropy_term_shift_nonneg {y p : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p)
    (hsupport : p = 0 → y = 0) :
    0 ≤ y * Real.log (y / p) + p * Real.exp (-1) := by
  by_cases hp0 : p = 0
  · simp only [hp0, hsupport hp0, zero_mul, add_zero, le_refl]
  · have hh := mul_le_mul_of_nonneg_left (mul_log_ge_neg_exp (div_nonneg hy hp)) hp
    rw [← mul_assoc, mul_div_cancel₀ y hp0] at hh
    nlinarith

theorem log_ratio_large_probability {ε y p : ℝ} (hε : 0 < ε)
    (hp : 0 < p) (hpε : p ≤ ε) (hy : Real.sqrt ε ≤ y) :
    Real.log (1 / ε) / 2 ≤ Real.log (y / p) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hr : Real.sqrt ε / ε ≤ y / p :=
    (div_le_div_of_nonneg_left hs.le hp hpε).trans
      (div_le_div_of_nonneg_right hy hp.le)
  have hh := Real.log_le_log (div_pos hs hε) hr
  rw [Real.log_div hs.ne' hε.ne', Real.log_sqrt hε.le] at hh
  rw [Real.log_div one_ne_zero hε.ne', Real.log_one]
  linarith

theorem diffuse_probability_square_bound {ε y p : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hp : 0 ≤ p) (hpε : p ≤ ε)
    (hsupport : p = 0 → y = 0) :
    y ^ 2 ≤ Real.sqrt ε * y +
      (2 / Real.log (1 / ε)) * (y * Real.log (y / p) + p * Real.exp (-1)) := by
  have hL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hs := relative_entropy_term_shift_nonneg hy hp hsupport
  have hcoeff : 0 ≤ 2 / Real.log (1 / ε) := div_nonneg (by norm_num) hL.le
  by_cases hlarge : Real.sqrt ε ≤ y
  · by_cases hp0 : p = 0
    · simp [hsupport hp0, hp0]
    · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hh := mul_le_mul_of_nonneg_left (log_ratio_large_probability hε hp' hpε hlarge) hy
      have he : y ≤ (2 / Real.log (1 / ε)) * (y * Real.log (y / p)) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hL).mpr
        nlinarith
      have hshift := mul_le_mul_of_nonneg_left (by positivity : 0 ≤ p * Real.exp (-1)) hcoeff
      have hroot : 0 ≤ Real.sqrt ε * y := mul_nonneg (Real.sqrt_nonneg _) hy
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  · have hsmall : y ≤ Real.sqrt ε := (lt_of_not_ge hlarge).le
    have hh := mul_le_mul_of_nonneg_right hsmall hy
    have hc := mul_nonneg hcoeff hs
    nlinarith

end EllipticLaw.Section4
