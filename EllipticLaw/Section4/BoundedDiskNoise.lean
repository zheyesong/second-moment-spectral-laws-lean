module

public import EllipticLaw.Section4.ComplexConvolution
public import EllipticLaw.Appendix.DiskProbabilityMeasure

/-! # Bounded planar noise for smoothing a singular entry law -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diskNoiseDensity (R : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (Real.pi * R ^ 2))⁻¹

theorem diskNoiseDensity_ne_top {R : ℝ} (hR : 0 < R) : diskNoiseDensity R ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))

theorem diskProbabilityMeasure_density_bound (R : ℝ) :
    diskProbabilityMeasure R ≤ diskNoiseDensity R • (volume : Measure ℂ) := by
  intro A
  change ((ENNReal.ofReal (Real.pi * R ^ 2))⁻¹ • (volume : Measure ℂ).restrict (Metric.ball 0 R)) A ≤ _
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self A) zero_le

theorem diskProbabilityMeasure_norm_bound (R : ℝ) :
    ∀ᵐ z ∂diskProbabilityMeasure R, ‖z‖ ≤ R := by
  filter_upwards [ae_diskProbabilityMeasure_mem_ball R] with z hz
  exact (by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le

theorem diskProbabilityMeasure_memLp {R : ℝ} (hR : 0 < R) :
    MemLp (fun z : ℂ => z) 2 (diskProbabilityMeasure R) := by
  letI := diskProbabilityMeasure_probability hR
  exact MemLp.of_bound aestronglyMeasurable_id R (diskProbabilityMeasure_norm_bound R)

theorem diskProbabilityMeasure_mean_norm_le {R : ℝ} (hR : 0 < R) :
    ‖∫ z : ℂ, z ∂diskProbabilityMeasure R‖ ≤ R := by
  letI := diskProbabilityMeasure_probability hR
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (diskProbabilityMeasure_norm_bound R)

theorem diskProbabilityMeasure_secondMoment_le {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂diskProbabilityMeasure R) ≤ R ^ 2 := by
  letI := diskProbabilityMeasure_probability hR
  have hh := integral_mono_ae (memLp_norm_square_integrable (diskProbabilityMeasure_memLp hR))
    (integrable_const (R ^ 2)) (by
      filter_upwards [diskProbabilityMeasure_norm_bound R] with z hz
      change ‖z‖ ^ 2 ≤ R ^ 2
      nlinarith [norm_nonneg z])
  simpa only [integral_const, probReal_univ, one_smul] using hh

end EllipticLaw.Section4
