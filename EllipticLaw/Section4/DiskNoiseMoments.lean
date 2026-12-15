module

public import EllipticLaw.Section4.DiskNoiseIsometries
public import EllipticLaw.Appendix.DiskCircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact second moments of normalized planar disk area -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem circleAverage_norm_sq (r : ℝ) :
    Real.circleAverage (fun z : ℂ => ‖z‖ ^ 2) 0 r = r ^ 2 := by
  calc
    _ = Real.circleAverage (fun _ : ℂ => r ^ 2) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖ = |r| := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
      simp only [hn, sq_abs]
    _ = _ := Real.circleAverage_const _ _ _

theorem integral_ball_norm_sq {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ in Metric.ball 0 R, ‖z‖ ^ 2) = Real.pi * R ^ 4 / 2 := by
  have hi : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) (Metric.ball 0 R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      (by fun_prop)).mono_set Metric.ball_subset_closedBall
  rw [integral_ball_eq_radial_circleAverage _ (by fun_prop) R hi]
  simp_rw [circleAverage_norm_sq]
  calc
    _ = (2 * Real.pi) * ∫ r in Set.Ioo (0 : ℝ) R, r ^ 3 := by
      rw [← integral_const_mul]
      congr 1
      funext r
      ring
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integral_pow]
      norm_num
      ring

theorem integral_disk_norm_sq {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂diskProbabilityMeasure R) = R ^ 2 / 2 := by
  rw [integral_diskProbabilityMeasure hR, integral_ball_norm_sq hR]
  field_simp

theorem integral_disk_re_sq {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, z.re ^ 2 ∂diskProbabilityMeasure R) = R ^ 2 / 4 := by
  have hr := continuous_integrable_diskProbabilityMeasure hR (fun z => z.re ^ 2) (by fun_prop)
  have hi := continuous_integrable_diskProbabilityMeasure hR (fun z => z.im ^ 2) (by fun_prop)
  have hnorm : (∫ z : ℂ, ‖z‖ ^ 2 ∂diskProbabilityMeasure R) =
      (∫ z : ℂ, z.re ^ 2 ∂diskProbabilityMeasure R) +
        ∫ z : ℂ, z.im ^ 2 ∂diskProbabilityMeasure R := by
    rw [← integral_add hr hi]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring)
  rw [integral_disk_norm_sq hR, ← integral_disk_re_sq_eq_im_sq R] at hnorm
  linarith

theorem integral_disk_im_sq {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, z.im ^ 2 ∂diskProbabilityMeasure R) = R ^ 2 / 4 := by
  rw [← integral_disk_re_sq_eq_im_sq, integral_disk_re_sq hR]

end EllipticLaw.Section4
