module

public import EllipticLaw.Section4.MeanDistanceInProbability

/-! # Circle-potential Fubini under a positive logarithmic moment -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem log_one_add_norm_integrable (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖)) ν := by
  have hb (w : ℂ) : Real.log (1 + ‖w‖) ≤ Real.log 2 + Real.log (1 + ‖w‖ ^ 2) := by
    have hFactor : 1 + ‖w‖ ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖w‖ - 1)]
    have hh := Real.log_le_log (show 0 < 1 + ‖w‖ by positivity) hFactor
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    exact hh
  apply ((integrable_const (Real.log 2)).add hLog).mono_nonneg
    (by fun_prop : Measurable (fun w : ℂ => Real.log (1 + ‖w‖))).aestronglyMeasurable
    (ae_of_all _ (fun w => Real.log_nonneg (by linarith [norm_nonneg w])))
  exact ae_of_all _ hb

theorem circle_log_positive_bound (w : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    max 0 (Real.log ‖circleMap 0 r θ - w‖) ≤ Real.log (1 + r) + Real.log (1 + ‖w‖) := by
  have hC : 0 ≤ Real.log (1 + r) + Real.log (1 + ‖w‖) :=
    add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg w]))
  apply max_le hC
  by_cases hZero : ‖circleMap 0 r θ - w‖ = 0
  · rw [hZero, Real.log_zero]
    exact hC
  · have hNorm := norm_sub_le (circleMap 0 r θ) w
    rw [norm_circleMap_zero, abs_of_pos hr] at hNorm
    have hFactor : ‖circleMap 0 r θ - w‖ ≤ (1 + r) * (1 + ‖w‖) := by
      nlinarith [mul_nonneg hr.le (norm_nonneg w)]
    have hh := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)) hFactor
    rwa [Real.log_mul (by positivity) (by positivity)] at hh

theorem circle_log_kernel_abs_logmoment_bound (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ θ : ℝ, |Real.log ‖circleMap 0 r θ - w‖| ∂uniformAngleMeasure) ≤
      2 * (Real.log (1 + r) + Real.log (1 + ‖w‖)) - Real.log r := by
  let F := fun θ : ℝ => Real.log ‖circleMap 0 r θ - w‖
  let C := Real.log (1 + r) + Real.log (1 + ‖w‖)
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by linarith))
    (Real.log_nonneg (by linarith [norm_nonneg w]))
  have hi : Integrable F uniformAngleMeasure := circle_log_kernel_angle_integrable w r
  have hp : Integrable (fun θ => max 0 (F θ)) uniformAngleMeasure :=
    (integrable_const C).mono_nonneg (by fun_prop : Measurable (fun θ => max 0 (F θ))).aestronglyMeasurable
      (ae_of_all _ (fun _ => le_max_left _ _)) (ae_of_all _ (circle_log_positive_bound w hr))
  have hpBound := integral_mono hp (integrable_const C) (circle_log_positive_bound w hr)
  rw [integral_const, probReal_univ, one_smul] at hpBound
  have he : (fun θ => |F θ|) = (fun θ => 2 * max 0 (F θ) - F θ) := by
    funext θ
    by_cases h : 0 ≤ F θ
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_left (le_of_not_ge h)]; ring
  have hLog : (∫ θ, F θ ∂uniformAngleMeasure) = Real.log (max r ‖w‖) := integral_circle_log_kernel_angle w hr
  have hLower := Real.log_le_log hr (le_max_left r ‖w‖)
  change (∫ θ, |F θ| ∂uniformAngleMeasure) ≤ 2 * C - Real.log r
  rw [he, integral_sub (hp.const_mul 2) hi, integral_const_mul, hLog]
  linarith

theorem logmoment_circle_log_kernel_prod_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℂ × ℝ => Real.log ‖circleMap 0 r p.2 - p.1‖) (ν.prod uniformAngleMeasure) := by
  let F := fun p : ℂ × ℝ => Real.log ‖circleMap 0 r p.2 - p.1‖
  have hm : Measurable F := by fun_prop
  let B := fun w : ℂ => 2 * (Real.log (1 + r) + Real.log (1 + ‖w‖)) - Real.log r
  have hiB : Integrable B ν :=
    (((integrable_const _).add (log_one_add_norm_integrable ν hLog)).const_mul 2).sub (integrable_const _)
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound ν uniformAngleMeasure hm.abs
    (fun _ => abs_nonneg _) B hiB (ae_of_all ν (fun w =>
      ⟨(circle_log_kernel_angle_integrable w r).abs, circle_log_kernel_abs_logmoment_bound w hr⟩))
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using! hh.1)

theorem circle_average_measure_potential_of_logmoment (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {r : ℝ} (hr : 0 < r) :
    (∫ θ, measureLogPotential ν (circleMap 0 r θ) ∂uniformAngleMeasure) =
      ∫ w, Real.log (max r ‖w‖) ∂ν := by
  have hi := logmoment_circle_log_kernel_prod_integrable ν hLog hr
  calc
    _ = ∫ w, (∫ θ, Real.log ‖circleMap 0 r θ - w‖ ∂uniformAngleMeasure) ∂ν :=
      (integral_integral_swap (f := fun w θ => Real.log ‖circleMap 0 r θ - w‖) hi).symm
    _ = _ := integral_congr_ae (ae_of_all ν (fun w => integral_circle_log_kernel_angle w hr))

end EllipticLaw.Section4
