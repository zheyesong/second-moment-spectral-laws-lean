module

public import EllipticLaw.Appendix.EllipticMeasureNormalization
public import EllipticLaw.Appendix.LogSmallBallConsequences
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Integrability of the target ellipse logarithmic potential

Area domination gives a quadratic small-ball bound at every center. Together
with bounded ellipse support this proves that the defining logarithmic integral
is an actual integrable function, including centers inside the ellipse.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def ellipseDensity (ρ : ℝ) : ℝ := ((volume (ellipse ρ))⁻¹).toReal

theorem ellipseDensity_nonneg (ρ : ℝ) : 0 ≤ ellipseDensity ρ := ENNReal.toReal_nonneg

theorem horizontalEllipticMeasure_le_area (ρ : ℝ) (s : Set ℂ) :
    horizontalEllipticMeasure ρ s ≤ ENNReal.ofReal (ellipseDensity ρ) * volume s := by
  have hi : (volume (ellipse ρ))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ellipse_volume_pos ρ).ne'
  rw [horizontalEllipticMeasure, Measure.smul_apply, smul_eq_mul, ellipseDensity,
    ENNReal.ofReal_toReal hi]
  gcongr
  exact Measure.restrict_le_self

theorem horizontalEllipticMeasure_smallBall (ρ : ℝ) (z : ℂ) :
    HasPowerSmallBall (horizontalEllipticMeasure ρ) (fun v => z - v)
      (ellipseDensity ρ * Real.pi) 2 := by
  intro t ht _
  have hs : {v : ℂ | ‖z - v‖ ≤ t} = Metric.closedBall z t := by
    ext v
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  rw [hs]
  calc
    _ ≤ ENNReal.ofReal (ellipseDensity ρ) * volume (Metric.closedBall z t) :=
      horizontalEllipticMeasure_le_area ρ _
    _ = ENNReal.ofReal ((ellipseDensity ρ * Real.pi) * t ^ (2 : ℝ)) := by
      rw [Complex.volume_closedBall, Real.rpow_two,
        ENNReal.ofReal_mul (mul_nonneg (ellipseDensity_nonneg ρ) Real.pi_pos.le),
        ENNReal.ofReal_mul (ellipseDensity_nonneg ρ), ENNReal.ofReal_pow ht.le]
      have hp : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
        rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
      rw [hp]
      ac_rfl

theorem ae_horizontalEllipticMeasure_mem_ellipse (ρ : ℝ) :
    ∀ᵐ v ∂horizontalEllipticMeasure ρ, v ∈ ellipse ρ := by
  unfold horizontalEllipticMeasure
  exact Measure.ae_smul_measure (ae_restrict_mem (ellipse_isOpen ρ).measurableSet) _

theorem horizontalEllipticMeasure_sub_memLp {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    MemLp (fun v => z - v) 2 (horizontalEllipticMeasure ρ) := by
  have := horizontalEllipticMeasure_probability hρ hρ1
  apply MemLp.of_bound (measurable_const.sub measurable_id).aestronglyMeasurable (‖z‖ + 3)
  filter_upwards [ae_horizontalEllipticMeasure_mem_ellipse ρ] with v hv
  have hn := ellipse_subset_closedBall_three hρ hρ1 hv
  rw [Metric.mem_closedBall, dist_zero_right] at hn
  have hh : ‖z‖ + ‖v‖ ≤ ‖z‖ + 3 := by gcongr
  exact (norm_sub_le z v).trans hh

theorem horizontalEllipticPotential_integrable {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    Integrable (fun v => Real.log ‖z - v‖) (horizontalEllipticMeasure ρ) := by
  have := horizontalEllipticMeasure_probability hρ hρ1
  exact (horizontalEllipticMeasure_smallBall ρ z).log_norm_integrable
    (measurable_const.sub measurable_id) (horizontalEllipticMeasure_sub_memLp hρ hρ1 z)
    (mul_nonneg (ellipseDensity_nonneg ρ) Real.pi_pos.le) (by norm_num)

end EllipticLaw
