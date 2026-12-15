module

public import EllipticLaw.Section4.LogMomentPotentialBound

/-! # Uniqueness from planar potentials under a positive logarithmic moment -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem logmoment_measure_eq_of_ae_potential_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hPot : measureLogPotential μ =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) : μ = ν := by
  have hLocal (T : ℝ) : localPotentialDistance μ ν T = 0 := by
    unfold localPotentialDistance
    have he : (fun z => |measureLogPotential μ z - measureLogPotential ν z|) =ᵐ[
        (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_of_ae hPot] with z hz
      simp only [hz, sub_self, abs_zero]
    rw [integral_congr_ae he, integral_zero]
  have hLe : boundedLipschitzDist μ ν ≤ 0 := by
    by_contra hn
    have hPos : 0 < boundedLipschitzDist μ ν := lt_of_not_ge hn
    obtain ⟨T, hT⟩ := ((cutoffDeficit_nat_tendsto ν).eventually
      (eventually_lt_nhds (show 0 < boundedLipschitzDist μ ν / 8 by positivity))).exists
    have hh := logmoment_boundedLipschitzDist_potential_bound μ ν hLogμ hLogν
      (show 0 < boundedLipschitzDist μ ν / 48 by positivity) (T : ℝ)
    rw [hLocal, hLocal, add_zero, mul_zero, add_zero] at hh
    linarith
  exact (boundedLipschitzDist_eq_zero_iff μ ν).mp (le_antisymm hLe (boundedLipschitzDist_nonneg μ ν))

theorem unit_rotation_logmoment_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {u : ℂ} (hu : ‖u‖ = 1) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (Measure.map (fun w => u * w) ν) := by
  have hMap : Measurable (fun w : ℂ => u * w) := by fun_prop
  have hm : Measurable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) :=
    Real.measurable_log.comp (by fun_prop)
  apply (integrable_map_measure hm.aestronglyMeasurable hMap.aemeasurable).mpr
  change Integrable (fun w : ℂ => Real.log (1 + ‖u * w‖ ^ 2)) ν
  simpa only [norm_mul, hu, one_mul] using! hLog

theorem rotationInvariant_of_ae_radial_potential_of_logmoment
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hPot : ∀ u : ℂ, ‖u‖ = 1 →
      (fun z => measureLogPotential ν (u * z)) =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) :
    RotationInvariant ν := by
  intro u hu
  have hEq : measureLogPotential (Measure.map (fun w => u * w) ν) =ᵐ[(volume : Measure ℂ)] measureLogPotential ν := by
    filter_upwards [hPot u⁻¹ (by simp only [norm_inv, hu, inv_one])] with z hz
    exact (unit_rotation_measureLogPotential ν hu z).trans hz
  exact logmoment_measure_eq_of_ae_potential_eq _ ν (unit_rotation_logmoment_integrable ν hLog hu) hLog hEq

theorem RotationInvariant.potential_eq_radialPressure_of_logmoment {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : RotationInvariant ν)
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {z : ℂ} (hz : z ≠ 0) :
    measureLogPotential ν z = radialLogPressure ν (Real.log (‖z‖ ^ 2)) / 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ht : Real.log (‖z‖ ^ 2) / 2 = Real.log ‖z‖ := by rw [Real.log_pow]; ring
  have hh := congrFun (hν.radialPotentialPressure_eq_of_logmoment hLog) (Real.log (‖z‖ ^ 2))
  unfold radialPotentialPressure at hh
  rw [ht, Real.exp_log hn] at hh
  rw [hν.potential_eq_norm z]
  linarith

theorem rotationInvariant_measure_eq_of_radialPressure_eq_of_logmoment (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : RotationInvariant μ) (hν : RotationInvariant ν)
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hH : radialLogPressure μ = radialLogPressure ν) : μ = ν := by
  apply logmoment_measure_eq_of_ae_potential_eq μ ν hLogμ hLogν
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  rw [hμ.potential_eq_radialPressure_of_logmoment hLogμ hz,
    hν.potential_eq_radialPressure_of_logmoment hLogν hz, hH]

end EllipticLaw.Section4
