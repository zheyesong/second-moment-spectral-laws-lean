module

public import EllipticLaw.Appendix.DiskCircleIntegral
public import EllipticLaw.Appendix.PlanarLogKernel
public import EllipticLaw.Appendix.RadialLogIntegral

/-! # The circle and disk averages of the planar logarithmic kernel -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem log_norm_sub_integrableOn_ball (w : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z - w‖) (Metric.ball (0 : ℂ) R) := by
  have hn : IntegrableOn (fun z : ℂ => ‖z - w‖) (Metric.ball (0 : ℂ) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      ((continuous_id.sub continuous_const).norm.continuousOn)).mono_set Metric.ball_subset_closedBall
  have hg := (planar_negative_log_integrable_bound w).1.mono_measure
    (Measure.restrict_le_self (s := Metric.ball (0 : ℂ) R))
  apply (hn.add hg).mono' ((measurable_id.sub measurable_const).norm.log.aestronglyMeasurable)
  exact ae_of_all _ (fun z => abs_log_norm_le_norm_add_gap (z - w))

theorem circleAverage_log_norm_sub_eq_log_max (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 r = Real.log (max r ‖w‖) := by
  by_cases hw : ‖w‖ ≤ r
  · rw [max_eq_left hw]
    apply circleAverage_log_norm_sub_const_of_mem_closedBall
    simpa only [Metric.mem_closedBall, dist_zero_right, abs_of_pos hr] using! hw
  · have hwr : r < ‖w‖ := lt_of_not_ge hw
    have hratio : 1 ≤ |r⁻¹ * ‖w‖| := by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)),
        ← div_eq_inv_mul]
      exact (one_le_div hr).mpr hwr.le
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
      zero_sub, norm_neg, Real.posLog_eq_log hratio, Real.log_mul (inv_ne_zero hr.ne')
        (norm_ne_zero_iff.mpr (norm_pos_iff.mp (hr.trans hwr))), Real.log_inv, max_eq_right hwr.le]
    ring

theorem integral_ball_log_norm_sub_eq_radial (w : ℂ) (R : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) R, Real.log ‖z - w‖) =
      2 * Real.pi * ∫ r in Set.Ioo (0 : ℝ) R, r * Real.log (max r ‖w‖) := by
  rw [integral_ball_eq_radial_circleAverage _ (by fun_prop) R (log_norm_sub_integrableOn_ball w R)]
  calc
    _ = ∫ r in Set.Ioo (0 : ℝ) R, 2 * Real.pi * (r * Real.log (max r ‖w‖)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [circleAverage_log_norm_sub_eq_log_max w hr.1]
      ring
    _ = _ := integral_const_mul _ _

def diskLogPotential (R : ℝ) (w : ℂ) : ℝ :=
  (∫ z in Metric.ball (0 : ℂ) R, Real.log ‖z - w‖) / (Real.pi * R ^ 2)

theorem diskLogPotential_formula {R : ℝ} (hR : 0 < R) (w : ℂ) :
    diskLogPotential R w = if ‖w‖ ≤ R then
      Real.log R - 1 / 2 + ‖w‖ ^ 2 / (2 * R ^ 2) else Real.log ‖w‖ := by
  unfold diskLogPotential
  rw [integral_ball_log_norm_sub_eq_radial, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  by_cases hw : ‖w‖ ≤ R
  · rw [ite_eq_left hw, integral_mul_log_max_of_ge (norm_nonneg _) hw]
    field_simp
    ring
  · rw [ite_eq_right hw, integral_mul_log_max_of_le hR.le (le_of_not_ge hw)]
    field_simp

def diskLogSmoothingKernel (R : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ ≤ R then Real.log R - 1 / 2 + ‖w‖ ^ 2 / (2 * R ^ 2) - Real.log ‖w‖ else 0

@[fun_prop] theorem diskLogSmoothingKernel_measurable (R : ℝ) : Measurable (diskLogSmoothingKernel R) := by
  unfold diskLogSmoothingKernel
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const

theorem diskLogPotential_sub_log_eq_kernel {R : ℝ} (hR : 0 < R) (w : ℂ) :
    diskLogPotential R w - Real.log ‖w‖ = diskLogSmoothingKernel R w := by
  rw [diskLogPotential_formula hR]
  by_cases hw : ‖w‖ ≤ R <;> simp [diskLogSmoothingKernel, hw]

theorem diskLogSmoothingKernel_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : R ≤ ‖w‖) :
    diskLogSmoothingKernel R w = 0 := by
  by_cases he : ‖w‖ ≤ R
  · have hn : ‖w‖ = R := le_antisymm he hw
    rw [diskLogSmoothingKernel, ite_eq_left he, hn]
    field_simp
    ring
  · simp only [diskLogSmoothingKernel, ite_eq_right he]

end EllipticLaw
