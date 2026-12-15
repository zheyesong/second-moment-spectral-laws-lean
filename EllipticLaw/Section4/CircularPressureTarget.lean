module
public import EllipticLaw.Section4.FockBrownRescaledRadial

/-! # The uniform unit disk and its explicit scalar pressure -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def circularProbabilityMeasure : ProbabilityMeasure ℂ :=
  ⟨diskProbabilityMeasure 1, diskProbabilityMeasure_probability zero_lt_one⟩

theorem circularProbabilityMeasure_ae_norm_le :
    ∀ᵐ w ∂(circularProbabilityMeasure : Measure ℂ), ‖w‖ ≤ 1 := by
  filter_upwards [ae_diskProbabilityMeasure_mem_ball 1] with w hw
  exact (by simpa only [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < 1).le

theorem circularProbabilityMeasure_logMoment :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) circularProbabilityMeasure :=
  compact_log_norm_square_integrable _ circularProbabilityMeasure_ae_norm_le

theorem circularProbabilityMeasure_rotationInvariant : RotationInvariant (circularProbabilityMeasure : Measure ℂ) := by
  intro u hu
  have hpre : (fun z : ℂ => u * z) ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball 0 1 := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_mul, hu, one_mul]
  have h := (complex_unit_mul_measurePreserving hu).restrict_preimage (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  rw [hpre] at h
  exact (h.smul_measure (ENNReal.ofReal (Real.pi * (1 : ℝ) ^ 2))⁻¹).map_eq

theorem circularProbabilityMeasure_potential (z : ℂ) :
    measureLogPotential circularProbabilityMeasure z = diskLogPotential 1 z := by
  change (∫ w, Real.log ‖z - w‖ ∂diskProbabilityMeasure 1) = _
  rw [integral_diskProbabilityMeasure zero_lt_one]
  unfold diskLogPotential
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun w => by dsimp only; rw [norm_sub_rev])

def circularScalarPressure (t : ℝ) : ℝ := if t ≤ 0 then Real.exp t - 1 else t

theorem circularProbabilityMeasure_radial_pressure (t : ℝ) :
    radialLogPressure circularProbabilityMeasure t = circularScalarPressure t := by
  have h := congrFun (circularProbabilityMeasure_rotationInvariant.radialPotentialPressure_eq
    circularProbabilityMeasure_ae_norm_le) t
  change 2 * measureLogPotential circularProbabilityMeasure (Real.exp (t / 2) : ℂ) =
    radialLogPressure circularProbabilityMeasure t at h
  rw [← h, circularProbabilityMeasure_potential, diskLogPotential_formula zero_lt_one]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hi : Real.exp (t / 2) ≤ 1 ↔ t ≤ 0 := by rw [Real.exp_le_one_iff]; constructor <;> intro hh <;> linarith
  by_cases ht : t ≤ 0
  · rw [if_pos (hi.mpr ht), circularScalarPressure, if_pos ht, Real.log_one, he]
    norm_num <;> ring
  · rw [if_neg (fun hh => ht (hi.mp hh)), circularScalarPressure, if_neg ht, Real.log_exp]
    ring

end EllipticLaw.Section4
