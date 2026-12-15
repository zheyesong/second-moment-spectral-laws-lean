module

public import EllipticLaw.Section5.NormalizedRadialLaw

/-! # The exact pressure identity under radius normalization -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem radialPressureKernel_div_scale {M : ℝ} (hM : 0 < M) (t q : ℝ) :
    radialPressureKernel (t - Real.log M) (q / M) = radialPressureKernel t q - Real.log M := by
  have hMax : max (Real.exp t / M) (q / M) = max (Real.exp t) q / M := by
    rcases le_total (Real.exp t) q with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hM.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hM.le)]
  unfold radialPressureKernel
  rw [Real.exp_sub, Real.exp_log hM, hMax,
    Real.log_div ((Real.exp_pos t).trans_le (le_max_left _ _)).ne' hM.ne']

theorem normalizedRadialLaw_pressure (ν : ProbabilityMeasure ℂ) {a : ℝ} (ha : 0 < a)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ a) (t : ℝ) :
    radialLogPressure ν t = Real.log (a ^ 2) +
      radialLogPressure (normalizedRadialLaw ν a) (t - Real.log (a ^ 2)) := by
  have hf : Measurable (fun z : ℂ => radialPressureKernel (t - Real.log (a ^ 2)) (‖z‖ ^ 2)) := by
    unfold radialPressureKernel
    fun_prop
  have hMap : radialLogPressure (normalizedRadialLaw ν a) (t - Real.log (a ^ 2)) =
      ∫ z : ℂ, (radialPressureKernel t (‖z‖ ^ 2) - Real.log (a ^ 2)) ∂(ν : Measure ℂ) := by
    change (∫ z : ℂ, radialPressureKernel (t - Real.log (a ^ 2)) (‖z‖ ^ 2)
      ∂Measure.map (fun z : ℂ => z / (a : ℂ)) (ν : Measure ℂ)) = _
    rw [integral_map (by fun_prop : Measurable (fun z : ℂ => z / (a : ℂ))).aemeasurable
      hf.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change radialPressureKernel (t - Real.log (a ^ 2)) (‖z / (a : ℂ)‖ ^ 2) =
        radialPressureKernel t (‖z‖ ^ 2) - Real.log (a ^ 2)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_pow]
      exact radialPressureKernel_div_scale (pow_pos ha 2) t (‖z‖ ^ 2))
  rw [integral_sub (radialPressureKernel_integrable _
    (compact_log_norm_square_integrable _ hBound) t) (integrable_const _), integral_const] at hMap
  have hEq : radialLogPressure (normalizedRadialLaw ν a) (t - Real.log (a ^ 2)) =
      radialLogPressure ν t - Real.log (a ^ 2) := by
    simpa only [radialLogPressure, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hMap
  linarith

end EllipticLaw.Section5
