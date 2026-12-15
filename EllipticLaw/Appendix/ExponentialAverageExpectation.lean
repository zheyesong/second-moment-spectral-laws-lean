module

public import EllipticLaw.Appendix.ExponentialAverageIntegral

/-! # Expected finite averages and characteristic-function gaps -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exponentialAverage_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    {m : ℕ} (hm : 0 < m) (Q : ℕ) (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) :
    Integrable (fun ω =>
      ‖unitCircleAverage m Q (c * Complex.exp ((t * Y ω : ℝ) * Complex.I))‖ ^ 2) μ := by
  apply Integrable.of_bound (by unfold unitCircleAverage; fun_prop) 1
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz : ‖c * Complex.exp ((t * Y ω : ℝ) * Complex.I)‖ = 1 := by
    rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hh := unitCircleAverage_norm_le hm Q _ hz
  nlinarith [norm_nonneg (unitCircleAverage m Q (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)))]

theorem exponentialAverage_expectation_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    {m : ℕ} (hm : 0 < m) (Q : ℕ) (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) :
    1 - 2 * (m * Q : ℕ) ^ 2 * (1 - (c * charFun (μ.map Y) t).re) ≤
      ∫ ω, ‖unitCircleAverage m Q (c * Complex.exp ((t * Y ω : ℝ) * Complex.I))‖ ^ 2 ∂μ := by
  have hI : Integrable (fun ω => c * Complex.exp ((t * Y ω : ℝ) * Complex.I)) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with ω
    rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hφ : charFun (μ.map Y) t = ∫ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have he : (∫ ω, (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)).re ∂μ) =
      (c * charFun (μ.map Y) t).re := by
    rw [hφ, ← integral_const_mul]
    simpa only [RCLike.re_eq_complex_re] using integral_re hI
  have hRi : Integrable (fun ω => (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using! hI.re
  have hSub : Integrable (fun ω => 1 - (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)).re) μ := by
    simpa only [Pi.sub_apply] using! (integrable_const (1 : ℝ)).sub hRi
  have hMul : Integrable (fun ω => 2 * (m * Q : ℕ) ^ 2 *
      (1 - (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)).re)) μ := hSub.const_mul _
  have hl : Integrable (fun ω => 1 - 2 * (m * Q : ℕ) ^ 2 *
      (1 - (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)).re)) μ :=
    (integrable_const 1).sub hMul
  have hH := exponentialAverage_square_integrable μ Y hY hm Q c hc t
  have hle := integral_mono hl hH (fun ω => ?_)
  · have heI : (∫ ω, 1 - 2 * (m * Q : ℕ) ^ 2 *
        (1 - (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)).re) ∂μ) =
        1 - 2 * (m * Q : ℕ) ^ 2 * (1 - (c * charFun (μ.map Y) t).re) := by
      rw [integral_sub (integrable_const 1) hMul,
        integral_const_mul, integral_sub (integrable_const 1) hRi, he]
      simp
    rwa [heI] at hle
  · have hz : ‖c * Complex.exp ((t * Y ω : ℝ) * Complex.I)‖ = 1 := by
      rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hh := unitCircleAverage_square_gap hm Q _ hz
    linarith

end EllipticLaw
