module

public import EllipticLaw.Appendix.FourierDoubleAverage
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Gaussian averages of squared characteristic functions under a density bound -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem norm_charFun_centered_gaussian (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal 0 v) t‖ = Real.exp (-((v : ℝ) / 2) * t ^ 2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, mul_zero, zero_mul, add_zero, sub_zero]
  ring

theorem characteristic_square_integrable_finite_measure (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Integrable (fun t => ‖charFun μ t‖ ^ 2) ν := by
  apply Integrable.of_bound (by fun_prop) (μ.real Set.univ ^ 2)
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le (μ := μ) t) 2

theorem centered_gaussian_charFun_integral_density_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (v : ℝ≥0) (hv : 0 < (v : ℝ)) (s : ℝ) :
    ‖∫ t, charFun (gaussianReal 0 v) (s - t) ∂μ‖ ≤
      (D : ℝ) * Real.sqrt (Real.pi / ((v : ℝ) / 2)) := by
  have hc : 0 < (v : ℝ) / 2 := by positivity
  have hg : Integrable (fun t : ℝ => Real.exp (-((v : ℝ) / 2) * (s - t) ^ 2)) :=
    (integrable_exp_neg_mul_sq hc).comp_sub_left s
  have hs : Integrable (fun t : ℝ => Real.exp (-((v : ℝ) / 2) * (s - t) ^ 2))
      ((D : ℝ≥0∞) • volume) := hg.smul_measure (by simp)
  calc
    _ ≤ ∫ t, ‖charFun (gaussianReal 0 v) (s - t)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ t, Real.exp (-((v : ℝ) / 2) * (s - t) ^ 2) ∂μ := by
      simp_rw [norm_charFun_centered_gaussian]
    _ ≤ ∫ t, Real.exp (-((v : ℝ) / 2) * (s - t) ^ 2) ∂((D : ℝ≥0∞) • volume) :=
      integral_mono_measure hD (ae_of_all _ fun t => (Real.exp_pos _).le) hs
    _ = _ := by
      rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
        integral_sub_left_eq_self (fun t : ℝ => Real.exp (-((v : ℝ) / 2) * t ^ 2)) volume s,
        integral_gaussian]

theorem gaussian_characteristic_square_density_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (v : ℝ≥0) (hv : 0 < (v : ℝ)) :
    (∫ t, ‖charFun μ t‖ ^ 2 ∂gaussianReal 0 v) ≤
      μ.real Set.univ * (D : ℝ) * Real.sqrt (Real.pi / ((v : ℝ) / 2)) := by
  have hh := double_charFun_integral (gaussianReal 0 v) μ
  have he : ∀ t : ℝ, (∫ s, Complex.exp ((s * t : ℝ) * Complex.I) ∂μ) = charFun μ t := by
    intro t
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards [] with s
    congr 1
    push_cast
    ring
  simp_rw [he, Complex.mul_conj', ← Complex.ofReal_pow] at hh
  rw [integral_complex_ofReal] at hh
  have hb := norm_integral_le_of_norm_le_const (μ := μ)
    (C := (D : ℝ) * Real.sqrt (Real.pi / ((v : ℝ) / 2)))
    (f := fun s => ∫ t, charFun (gaussianReal 0 v) (s - t) ∂μ)
    (ae_of_all _ fun s => centered_gaussian_charFun_integral_density_bound μ hD v hv s)
  rw [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun t => sq_nonneg _))] at hb
  nlinarith

end EllipticLaw
