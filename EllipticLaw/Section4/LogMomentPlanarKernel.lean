module

public import EllipticLaw.Section4.RadialLogMomentPotential

/-! # Planar logarithmic-potential integrability under a positive log moment -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem log_norm_sub_positive_bound (z w : ℂ) {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    max 0 (Real.log ‖z - w‖) ≤ Real.log (1 + R) + Real.log (1 + ‖w‖) := by
  have hC : 0 ≤ Real.log (1 + R) + Real.log (1 + ‖w‖) :=
    add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg w]))
  apply max_le hC
  by_cases hZero : ‖z - w‖ = 0
  · rw [hZero, Real.log_zero]; exact hC
  · have hFactor : ‖z - w‖ ≤ (1 + R) * (1 + ‖w‖) := by
      have hh := norm_sub_le z w
      nlinarith [mul_nonneg hR (norm_nonneg w)]
    have hh := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)) hFactor
    rwa [Real.log_mul (by positivity) (by positivity)] at hh

theorem log_norm_sub_abs_logmoment_bound (z w : ℂ) {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    |Real.log ‖z - w‖| ≤ Real.log (1 + R) + Real.log (1 + ‖w‖) + logCutoffGap 1 (z - w) := by
  have hPos := log_norm_sub_positive_bound z w hR hz
  have hNeg : -Real.log ‖z - w‖ ≤ logCutoffGap 1 (z - w) := by
    simpa only [logCutoffGap, Real.log_one, zero_sub] using! le_max_right 0 (-Real.log ‖z - w‖)
  have hC : 0 ≤ Real.log (1 + R) + Real.log (1 + ‖w‖) :=
    add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg w]))
  apply abs_le.mpr
  constructor <;> linarith [le_max_right 0 (Real.log ‖z - w‖), logCutoffGap_nonneg 1 (z - w)]

theorem logmoment_measure_log_kernel_prod_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (z : ℂ)
    {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖z + p.2 - p.1‖)
      (ν.prod ((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) R))) := by
  let E := Metric.ball (0 : ℂ) R
  let m := (volume : Measure ℂ).restrict E
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let C := fun w : ℂ => Real.log (1 + (‖z‖ + R)) + Real.log (1 + ‖w‖)
  let F := fun p : ℂ × ℂ => Real.log ‖z + p.2 - p.1‖
  have hm : Measurable F := by fun_prop
  have hFib (w : ℂ) : Integrable (fun v => |F (w, v)|) m ∧
      (∫ v, |F (w, v)| ∂m) ≤ m.real Set.univ * C w + Real.pi / 2 := by
    have he (v : ℂ) : z + v - w = v - (w - z) := by ring
    have hiLog : Integrable (fun v => F (w, v)) m := by
      simpa only [F, he] using! log_norm_sub_integrableOn_ball (w - z) R
    have hg := planar_negative_log_restrict_bound (w - z) E
    have hMajor : Integrable (fun v => C w + logCutoffGap 1 (v - (w - z))) m := (integrable_const _).add hg.1
    have hBound : ∀ᵐ v ∂m, |F (w, v)| ≤ C w + logCutoffGap 1 (v - (w - z)) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
      have hvn : ‖v‖ ≤ R := (by simpa only [E, Metric.mem_ball, dist_zero_right] using! hv : ‖v‖ < R).le
      have hzn : ‖z + v‖ ≤ ‖z‖ + R := (norm_add_le z v).trans (add_le_add (le_refl _) hvn)
      have hh := log_norm_sub_abs_logmoment_bound (z + v) w (by positivity : 0 ≤ ‖z‖ + R) hzn
      simpa only [F, C, he] using! hh
    have hh := integral_mono_ae hiLog.abs hMajor hBound
    rw [integral_add (integrable_const _) hg.1, integral_const, smul_eq_mul] at hh
    exact ⟨hiLog.abs, hh.trans (add_le_add (le_refl _) hg.2)⟩
  have hiB : Integrable (fun w => m.real Set.univ * C w + Real.pi / 2) ν :=
    (((integrable_const _).add (log_one_add_norm_integrable ν hLog)).const_mul _).add (integrable_const _)
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound ν m hm.abs
    (fun _ => abs_nonneg _) _ hiB (ae_of_all ν hFib)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using! hh.1)

theorem logmoment_measureLogPotential_shift_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (z : ℂ)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun v => measureLogPotential ν (z + v)) (Metric.ball (0 : ℂ) R) :=
  (logmoment_measure_log_kernel_prod_integrable ν hLog z hR).integral_prod_right

theorem logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (T : ℝ) :
    IntegrableOn (measureLogPotential ν) (Metric.closedBall (0 : ℂ) T) := by
  have hi := logmoment_measureLogPotential_shift_integrable ν hLog 0
    (show 0 < max T 0 + 1 by positivity)
  have hi' : IntegrableOn (measureLogPotential ν) (Metric.ball (0 : ℂ) (max T 0 + 1)) := by
    simpa only [zero_add] using! hi
  exact hi'.mono_set (Metric.closedBall_subset_ball (by linarith [le_max_left T 0]))

end EllipticLaw.Section4
