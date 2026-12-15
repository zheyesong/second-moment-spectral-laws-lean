module

public import EllipticLaw.Appendix.DiskSmoothingKernel

/-! # The logarithmic disk smoothing kernel has an explicit mass -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_diskLogSmoothingKernel {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, diskLogSmoothingKernel R z) = Real.pi * R ^ 2 / 4 := by
  have hi := diskLogSmoothingKernel_integrable hR
  calc
    _ = ∫ z in Metric.ball (0 : ℂ) R, diskLogSmoothingKernel R z := by
      conv_lhs => rw [← diskLogSmoothingKernel_eq_indicator hR]
      rw [integral_indicator measurableSet_ball]
    _ = ∫ r in Set.Ioo (0 : ℝ) R, r * (2 * Real.pi) *
        (Real.log R - 1 / 2 + r ^ 2 / (2 * R ^ 2) - Real.log r) := by
      rw [integral_ball_eq_radial_circleAverage _ (diskLogSmoothingKernel_measurable R) R hi.integrableOn]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [circleAverage_diskLogSmoothingKernel hr.1 hr.2]
    _ = (2 * Real.pi) * ∫ r in Set.Ioo (0 : ℝ) R,
        r * (Real.log R - 1 / 2 + r ^ 2 / (2 * R ^ 2) - Real.log r) := by
      rw [← integral_const_mul]
      congr 1
      funext r
      ring
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integral_radial_disk_smoothing hR]
      ring

theorem integral_abs_diskLogSmoothingKernel {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, |diskLogSmoothingKernel R z|) = Real.pi * R ^ 2 / 4 := by
  calc
    _ = ∫ z : ℂ, diskLogSmoothingKernel R z := by
      apply integral_congr_ae
      filter_upwards [ae_diskLogSmoothingKernel_nonneg hR] with z hz
      exact abs_of_nonneg hz
    _ = _ := integral_diskLogSmoothingKernel hR

def normalizedDiskLogKernel (R : ℝ) (z : ℂ) : ℝ :=
  (4 / (Real.pi * R ^ 2)) * diskLogSmoothingKernel R z

@[fun_prop] theorem normalizedDiskLogKernel_measurable (R : ℝ) : Measurable (normalizedDiskLogKernel R) :=
  (diskLogSmoothingKernel_measurable R).const_mul _

theorem normalizedDiskLogKernel_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (normalizedDiskLogKernel R) (volume : Measure ℂ) :=
  (diskLogSmoothingKernel_integrable hR).const_mul _

theorem integral_normalizedDiskLogKernel {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, normalizedDiskLogKernel R z) = 1 := by
  change (∫ z : ℂ, (4 / (Real.pi * R ^ 2)) * diskLogSmoothingKernel R z) = 1
  rw [integral_const_mul, integral_diskLogSmoothingKernel hR]
  field_simp

theorem ae_normalizedDiskLogKernel_nonneg {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂(volume : Measure ℂ), 0 ≤ normalizedDiskLogKernel R z := by
  filter_upwards [ae_diskLogSmoothingKernel_nonneg hR] with z hz
  exact mul_nonneg (by positivity) hz

theorem integral_abs_normalizedDiskLogKernel {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, |normalizedDiskLogKernel R z|) = 1 := by
  calc
    _ = ∫ z : ℂ, normalizedDiskLogKernel R z := by
      apply integral_congr_ae
      filter_upwards [ae_normalizedDiskLogKernel_nonneg hR] with z hz
      exact abs_of_nonneg hz
    _ = _ := integral_normalizedDiskLogKernel hR

theorem normalizedDiskLogKernel_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    normalizedDiskLogKernel R z = 0 := by
  rw [normalizedDiskLogKernel, diskLogSmoothingKernel_zero_of_norm_ge hR hz, mul_zero]

end EllipticLaw
