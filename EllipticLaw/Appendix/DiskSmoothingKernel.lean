module

public import EllipticLaw.Appendix.DiskLogKernel

/-! # Positivity, support and integrability of the logarithmic disk smoothing kernel -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diskLogSmoothingKernel_nonneg_off_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ≠ 0) :
    0 ≤ diskLogSmoothingKernel R w := by
  by_cases hn : ‖w‖ ≤ R
  · rw [diskLogSmoothingKernel, ite_eq_left hn]
    have hn0 := norm_pos_iff.mpr hw
    have hq := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hn0) (sq_pos_of_pos hR))
    rw [Real.log_div (pow_ne_zero _ hn0.ne') (pow_ne_zero _ hR.ne'), Real.log_pow, Real.log_pow] at hq
    have he : ‖w‖ ^ 2 / (2 * R ^ 2) = (‖w‖ ^ 2 / R ^ 2) / 2 := by ring
    rw [he]
    linarith
  · simp only [diskLogSmoothingKernel, ite_eq_right hn, le_rfl]

theorem ae_diskLogSmoothingKernel_nonneg {R : ℝ} (hR : 0 < R) :
    ∀ᵐ w ∂(volume : Measure ℂ), 0 ≤ diskLogSmoothingKernel R w := by
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with w hw
  exact diskLogSmoothingKernel_nonneg_off_zero hR hw

theorem diskLogSmoothingKernel_eq_indicator {R : ℝ} (hR : 0 < R) :
    (Metric.ball (0 : ℂ) R).indicator (diskLogSmoothingKernel R) = diskLogSmoothingKernel R := by
  funext w
  by_cases hw : w ∈ Metric.ball (0 : ℂ) R
  · exact Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem hw]
    have hn : R ≤ ‖w‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using! hw
    exact (diskLogSmoothingKernel_zero_of_norm_ge hR hn).symm

theorem diskLogSmoothingKernel_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (diskLogSmoothingKernel R) (volume : Measure ℂ) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (by
      have hh : (volume : Measure ℂ) (Metric.ball (0 : ℂ) R) < ∞ := measure_ball_lt_top
      exact hh.ne)
  have hnorm : IntegrableOn (fun w : ℂ => ‖w‖ ^ 2) (Metric.ball (0 : ℂ) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      ((continuous_norm.pow 2).continuousOn)).mono_set Metric.ball_subset_closedBall
  have hlog : IntegrableOn (fun w : ℂ => Real.log ‖w‖) (Metric.ball (0 : ℂ) R) := by
    simpa only [sub_zero] using! log_norm_sub_integrableOn_ball 0 R
  have hi : IntegrableOn (diskLogSmoothingKernel R) (Metric.ball (0 : ℂ) R) := by
    apply (((integrable_const (Real.log R - 1 / 2)).add (hnorm.div_const (2 * R ^ 2))).sub hlog).congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hn : ‖w‖ ≤ R := (by simpa only [Metric.mem_ball, dist_zero_right] using! hw : ‖w‖ < R).le
    simp only [Pi.sub_apply, Pi.add_apply, diskLogSmoothingKernel, ite_eq_left hn]
  have hh := (integrable_indicator_iff measurableSet_ball).mpr hi
  rwa [diskLogSmoothingKernel_eq_indicator hR] at hh

theorem circleAverage_norm_comp (f : ℝ → ℝ) (r : ℝ) :
    Real.circleAverage (fun z : ℂ => f ‖z‖) 0 r = f |r| := by
  calc
    _ = Real.circleAverage (fun _ : ℂ => f |r|) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      dsimp only
      have hn : ‖z‖ = |r| := by simpa only [Metric.mem_sphere, dist_zero_right] using! hz
      rw [hn]
    _ = _ := Real.circleAverage_const _ _ _

theorem circleAverage_diskLogSmoothingKernel {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    Real.circleAverage (diskLogSmoothingKernel R) 0 r =
      Real.log R - 1 / 2 + r ^ 2 / (2 * R ^ 2) - Real.log r := by
  have he : diskLogSmoothingKernel R = (fun w : ℂ =>
      (fun t : ℝ => if t ≤ R then Real.log R - 1 / 2 + t ^ 2 / (2 * R ^ 2) - Real.log t else 0) ‖w‖) := rfl
  rw [he]
  have hh := circleAverage_norm_comp
    (fun t : ℝ => if t ≤ R then Real.log R - 1 / 2 + t ^ 2 / (2 * R ^ 2) - Real.log t else 0) r
  simpa only [abs_of_pos hr, ite_eq_left hrR.le] using! hh

end EllipticLaw
