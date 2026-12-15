module

public import EllipticLaw.Section4.RadialDistributionLimits

/-! # An actual uniform angle probability measure realizing circle averages -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))

instance uniformAngle_probability : IsProbabilityMeasure uniformAngleMeasure := by
  constructor
  rw [uniformAngleMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem integral_uniformAngleMeasure (f : ℝ → ℝ) :
    (∫ θ, f θ ∂uniformAngleMeasure) = (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f θ := by
  rw [uniformAngleMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integrable_uniformAngleMeasure {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc (0 : ℝ) (2 * Real.pi))) : Integrable f uniformAngleMeasure :=
  hf.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))

theorem integral_uniformAngleMeasure_circleMap (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ, f (circleMap 0 r θ) ∂uniformAngleMeasure) = Real.circleAverage f 0 r := by
  rw [integral_uniformAngleMeasure, Real.circleAverage,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul]

theorem circle_log_kernel_angle_integrable (w : ℂ) (r : ℝ) :
    Integrable (fun θ : ℝ => Real.log ‖circleMap 0 r θ - w‖) uniformAngleMeasure :=
  integrable_uniformAngleMeasure (circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (a := w) r).1

theorem integral_circle_log_kernel_angle (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ θ : ℝ, Real.log ‖circleMap 0 r θ - w‖ ∂uniformAngleMeasure) = Real.log (max r ‖w‖) := by
  rw [integral_uniformAngleMeasure_circleMap (fun z => Real.log ‖z - w‖) r,
    circleAverage_log_norm_sub_eq_log_max w hr]

end EllipticLaw.Section4
