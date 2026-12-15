module

public import EllipticLaw.Section5.CircularRadiusLaws
public import EllipticLaw.Section5.AnnularGapDensity

/-! # Radius-circular laws are actual scalar pushforwards of the unit disk -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem map_positive_mul_complex_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : ℂ => (r : ℂ) * z) (volume : Measure ℂ) =
      (ENNReal.ofReal (r ^ 2))⁻¹ • volume := by
  have h := map_sqrt_mul_complex_volume (sq_pos_of_pos hr)
  simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hr, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr)] using h

theorem map_positive_mul_unit_disk {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : ℂ => (r : ℂ) * z) (diskProbabilityMeasure 1) = diskProbabilityMeasure r := by
  have hPre : (fun z : ℂ => (r : ℂ) * z) ⁻¹' Metric.ball (0 : ℂ) r = Metric.ball 0 1 := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    constructor <;> intro h <;> nlinarith
  have hRestrict : Measure.map (fun z : ℂ => (r : ℂ) * z)
      ((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) 1)) =
        (ENNReal.ofReal (r ^ 2))⁻¹ • (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) r) := by
    rw [← hPre, ← Measure.restrict_map (by fun_prop) measurableSet_ball,
      map_positive_mul_complex_volume hr, Measure.restrict_smul]
  rw [diskProbabilityMeasure, Measure.map_smul _ (by fun_prop), hRestrict,
    diskProbabilityMeasure, smul_smul]
  simp only [one_pow, mul_one]
  rw [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.mul_inv]
  · exact Or.inr ENNReal.ofReal_ne_top
  · exact Or.inl ENNReal.ofReal_ne_top

theorem circularRadiusLaw_eq_unit_disk_map {r : ℝ} (hr : 0 ≤ r) :
    circularRadiusLaw r = circularProbabilityMeasure.map (fun z : ℂ => (r : ℂ) * z) := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases hp : 0 < r
  · rw [circularRadiusLaw_positive hp]
    exact (map_positive_mul_unit_disk hp).symm
  · have he : r = 0 := le_antisymm (le_of_not_gt hp) hr
    subst r
    rw [circularRadiusLaw_zero]
    change Measure.dirac (0 : ℂ) = Measure.map (fun z : ℂ => (0 : ℂ) * z)
      (circularProbabilityMeasure : Measure ℂ)
    simp

end EllipticLaw.Section5
