module

public import EllipticLaw.Appendix.EllipseAreaMap
public import EllipticLaw.Appendix.EllipticPotentialIntegrability
public import EllipticLaw.Appendix.RadialCircleIntegrability

/-! # The actual ellipse potential as an integrable radial circle average -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipseStretch_log_integrableOn_unitBall {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    IntegrableOn (fun u => Real.log ‖z-ellipseStretch ρ u‖) (Metric.ball (0:ℂ) 1) := by
  have hf : Measurable (ellipseStretch ρ) := (ellipseStretch ρ).continuous_of_finiteDimensional.measurable
  have hMP : MeasurePreserving (ellipseStretch ρ) (diskProbabilityMeasure 1) (horizontalEllipticMeasure ρ) :=
    ⟨hf,ellipse_measure_map_disk hρ hρ1⟩
  have hi := hMP.integrable_comp_of_integrable (horizontalEllipticPotential_integrable hρ hρ1 z)
  change Integrable (fun u => Real.log ‖z-ellipseStretch ρ u‖)
    ((ENNReal.ofReal (Real.pi*1^2))⁻¹ • volume.restrict (Metric.ball (0:ℂ) 1)) at hi
  norm_num only [one_pow,mul_one] at hi
  exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos))).mp hi

theorem ellipseStretch_log_integrableOn_ball {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : R ≤ 1) (z : ℂ) :
    IntegrableOn (fun u => Real.log ‖z-ellipseStretch ρ u‖) (Metric.ball (0:ℂ) R) :=
  (ellipseStretch_log_integrableOn_unitBall hρ hρ1 z).mono_set (Metric.ball_subset_ball hR)

theorem horizontalEllipticPotential_radial {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    horizontalEllipticPotential ρ z =
      (∫ r in (0:ℝ)..1, r*(2*Real.pi)*Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r)/Real.pi := by
  rw [horizontalEllipticPotential_eq_disk_stretch hρ hρ1,integral_diskProbabilityMeasure zero_lt_one]
  norm_num only [one_pow,mul_one]
  rw [integral_ball_eq_radial_circleAverage _ (by fun_prop) 1 (ellipseStretch_log_integrableOn_unitBall hρ hρ1 z),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]

end EllipticLaw
