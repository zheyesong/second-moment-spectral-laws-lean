module

public import EllipticLaw.Section4.DiskPotentialRecovery

/-! # Positivity and exact total mass of the disk-average potential excess -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem disk_potential_excess_eq_density_ae (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R) :
    (fun z => diskAverage R (measureLogPotential ν) z - measureLogPotential ν z) =ᵐ[(volume : Measure ℂ)]
      (fun z => (Real.pi * R ^ 2 / 4) * diskPotentialDensity ν R z) := by
  have hFactor : (Real.pi * R ^ 2 / 4) * (4 / (Real.pi * R ^ 2)) = 1 := by
    field_simp
  filter_upwards [diskPotentialDensity_eq_potential_difference_ae ν hLog hR] with z hz
  rw [hz, ← mul_assoc, hFactor, one_mul]

theorem disk_potential_excess_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => diskAverage R (measureLogPotential ν) z - measureLogPotential ν z) (volume : Measure ℂ) :=
  ((diskPotentialDensity_integrable ν hR).const_mul (Real.pi * R ^ 2 / 4)).congr
    (disk_potential_excess_eq_density_ae ν hLog hR).symm

theorem integral_disk_potential_excess (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R) :
    (∫ z : ℂ, diskAverage R (measureLogPotential ν) z - measureLogPotential ν z) = Real.pi * R ^ 2 / 4 := by
  rw [integral_congr_ae (disk_potential_excess_eq_density_ae ν hLog hR),
    integral_const_mul, integral_diskPotentialDensity ν hR, mul_one]

theorem ae_disk_potential_excess_nonneg (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂(volume : Measure ℂ), measureLogPotential ν z ≤ diskAverage R (measureLogPotential ν) z := by
  filter_upwards [disk_potential_excess_eq_density_ae ν hLog hR, ae_diskPotentialDensity_nonneg ν hR] with z he hn
  have hh : 0 ≤ (Real.pi * R ^ 2 / 4) * diskPotentialDensity ν R z := by positivity
  linarith

end EllipticLaw.Section4
