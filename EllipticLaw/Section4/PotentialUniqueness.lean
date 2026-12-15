module

public import EllipticLaw.Section4.RadialPotentialPressure

/-! # Compact probability measures are determined by their planar-a.e. potentials -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem compact_measure_eq_of_ae_potential_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B C : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) (hC : ∀ᵐ w ∂ν, ‖w‖ ≤ C)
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
    have hh := boundedLipschitzDist_potential_bound μ ν hB hC
      (show 0 < boundedLipschitzDist μ ν / 24 by positivity) C
    rw [hLocal, hLocal, cutoffDeficit_eq_zero_of_norm_bound ν hC, add_zero, mul_zero, add_zero] at hh
    linarith
  exact (boundedLipschitzDist_eq_zero_iff μ ν).mp (le_antisymm hLe (boundedLipschitzDist_nonneg μ ν))

theorem rotationInvariant_of_ae_radial_potential (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hPot : ∀ u : ℂ, ‖u‖ = 1 →
      (fun z => measureLogPotential ν (u * z)) =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) :
    RotationInvariant ν := by
  intro u hu
  have hMap : Measurable (fun w : ℂ => u * w) := by fun_prop
  have hBound : ∀ᵐ w ∂Measure.map (fun w => u * w) ν, ‖w‖ ≤ B := by
    apply (ae_map_iff hMap.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    filter_upwards [hB] with w hw
    simpa only [norm_mul, hu, one_mul] using! hw
  have hEq : measureLogPotential (Measure.map (fun w => u * w) ν) =ᵐ[(volume : Measure ℂ)] measureLogPotential ν := by
    filter_upwards [hPot u⁻¹ (by simp only [norm_inv, hu, inv_one])] with z hz
    exact (unit_rotation_measureLogPotential ν hu z).trans hz
  exact compact_measure_eq_of_ae_potential_eq _ ν hBound hB hEq

end EllipticLaw.Section4
