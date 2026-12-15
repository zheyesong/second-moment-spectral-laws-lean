module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! # A compact Fourier smoothing kernel for Appendix A.3

The square of sinc is nonnegative and bounded below near zero. Its Fourier
representation only uses a bounded interval of frequencies.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_real_exp_char (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((t * x : ℝ) * Complex.I)) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I]

theorem sinc_half_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ Real.sinc x := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : x ^ 2 ≤ 1 := by rcases abs_le.mp hx with ⟨h1,h2⟩; nlinarith
  have hs := Real.cos_le_sinc (x := x) (by linarith [Real.pi_gt_three])
  linarith

theorem sinc_square_lower_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    1 / 4 ≤ Real.sinc x ^ 2 := by
  have hh := sinc_half_le_of_abs_le_one hx
  nlinarith

theorem sinc_square_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun x : ℝ => Real.sinc (r * x) ^ 2) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hh := Real.abs_sinc_le_one (r * x)
  rcases abs_le.mp hh with ⟨h1,h2⟩
  nlinarith

theorem interval_exp_char_integral {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫ t in Set.Icc (-r) r, Complex.exp ((t * y : ℝ) * Complex.I)) =
      (2 * r * Real.sinc (r * y) : ℝ) := by
  have h := integral_charFun_Icc (μ := Measure.dirac y) hr
  simpa only [charFun_apply_real, integral_dirac, intervalIntegral.integral_of_le
    (by linarith : -r ≤ r), integral_Icc_eq_integral_Ioc, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using h

end EllipticLaw
