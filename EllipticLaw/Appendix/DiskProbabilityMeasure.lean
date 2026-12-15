module

public import EllipticLaw.Appendix.LogPotentialDiskAverage

/-! # Normalized disk area and disk averaging -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem complex_volume_ball_eq_ofReal {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℂ) (Metric.ball 0 R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hR]
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  exact mul_comm _ _

def diskProbabilityMeasure (R : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (Real.pi * R ^ 2))⁻¹ • volume.restrict (Metric.ball (0 : ℂ) R)

theorem diskProbabilityMeasure_probability {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (diskProbabilityMeasure R) := by
  constructor
  rw [diskProbabilityMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    complex_volume_ball_eq_ofReal hR.le, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < Real.pi * R ^ 2)) ENNReal.ofReal_ne_top

theorem ae_diskProbabilityMeasure_mem_ball (R : ℝ) :
    ∀ᵐ v ∂diskProbabilityMeasure R, v ∈ Metric.ball (0 : ℂ) R :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

theorem integral_diskProbabilityMeasure {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) :
    (∫ v, f v ∂diskProbabilityMeasure R) =
      (∫ v in Metric.ball (0 : ℂ) R, f v) / (Real.pi * R ^ 2) := by
  rw [diskProbabilityMeasure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * R ^ 2), smul_eq_mul]
  ring

theorem diskAverage_eq_integral_diskProbabilityMeasure {R : ℝ} (hR : 0 < R)
    (f : ℂ → ℝ) (z : ℂ) :
    diskAverage R f z = ∫ v, f (z + v) ∂diskProbabilityMeasure R := by
  rw [integral_diskProbabilityMeasure hR]
  rfl

end EllipticLaw
