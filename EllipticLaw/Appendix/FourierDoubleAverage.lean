module

public import EllipticLaw.Appendix.FourierSincKernel

/-! # Double Fourier averaging and the squared-sinc identity -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exp_char_difference_factor (s t y : ℝ) :
    Complex.exp (((s - t) * y : ℝ) * Complex.I) =
      Complex.exp ((s * y : ℝ) * Complex.I) *
        conj (Complex.exp ((t * y : ℝ) * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

theorem double_exp_char_integral (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    (∫ s, ∫ t, Complex.exp (((s - t) * y : ℝ) * Complex.I) ∂ν ∂ν) =
      (∫ s, Complex.exp ((s * y : ℝ) * Complex.I) ∂ν) *
        conj (∫ s, Complex.exp ((s * y : ℝ) * Complex.I) ∂ν) := by
  simp_rw [exp_char_difference_factor, integral_const_mul, integral_conj,
    integral_mul_const]

theorem double_charFun_integral (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ s, ∫ t, charFun μ (s - t) ∂ν ∂ν) =
      ∫ y, (∫ s, Complex.exp ((s * y : ℝ) * Complex.I) ∂ν) *
        conj (∫ s, Complex.exp ((s * y : ℝ) * Complex.I) ∂ν) ∂μ := by
  have hF : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      Complex.exp (((p.1.1 - p.1.2) * p.2 : ℝ) * Complex.I)) ((ν.prod ν).prod μ) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun p => by rw [Complex.norm_exp_ofReal_mul_I]
  have hG := hF.integral_prod_left
  calc
    _ = ∫ p : ℝ × ℝ, ∫ y, Complex.exp (((p.1 - p.2) * y : ℝ) * Complex.I) ∂μ ∂(ν.prod ν) := by
      rw [integral_prod _ hG]
      rfl
    _ = ∫ y, ∫ p : ℝ × ℝ, Complex.exp (((p.1 - p.2) * y : ℝ) * Complex.I) ∂(ν.prod ν) ∂μ :=
      integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hy : Integrable (fun p : ℝ × ℝ =>
          Complex.exp (((p.1 - p.2) * y : ℝ) * Complex.I)) (ν.prod ν) := by
        apply Integrable.of_bound (by fun_prop) 1
        exact ae_of_all _ fun p => by rw [Complex.norm_exp_ofReal_mul_I]
      rw [integral_prod _ hy, double_exp_char_integral]

theorem double_interval_charFun_sinc_square (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    (∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (-r) r, charFun μ (s - t)) =
      ((4 * r ^ 2 * ∫ y, Real.sinc (r * y) ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [double_charFun_integral]
  simp_rw [interval_exp_char_integral hr, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul]
  calc
    _ = ((∫ y, 2 * r * Real.sinc (r * y) * (2 * r * Real.sinc (r * y)) ∂μ : ℝ) : ℂ) := integral_complex_ofReal
    _ = _ := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      ring

end EllipticLaw
