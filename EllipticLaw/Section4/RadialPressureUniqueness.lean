module

public import EllipticLaw.Section4.PotentialUniqueness

/-! # The radial pressure determines an actual rotation-invariant compact law -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem RotationInvariant.potential_eq_norm {ν : Measure ℂ} (hν : RotationInvariant ν) (z : ℂ) :
    measureLogPotential ν z = measureLogPotential ν (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst z; simp
  · let u := z / (‖z‖ : ℂ)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      exact div_self hn
    have he : u * (‖z‖ : ℂ) = z := div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hn)
    calc
      _ = measureLogPotential ν (u * (‖z‖ : ℂ)) := congrArg (measureLogPotential ν) he.symm
      _ = _ := hν.potential_mul hu _

theorem RotationInvariant.potential_eq_radialPressure {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {z : ℂ} (hz : z ≠ 0) :
    measureLogPotential ν z = radialLogPressure ν (Real.log (‖z‖ ^ 2)) / 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ht : Real.log (‖z‖ ^ 2) / 2 = Real.log ‖z‖ := by rw [Real.log_pow]; ring
  have hh := congrFun (hν.radialPotentialPressure_eq hB) (Real.log (‖z‖ ^ 2))
  unfold radialPotentialPressure at hh
  rw [ht, Real.exp_log hn] at hh
  rw [hν.potential_eq_norm z]
  linarith

theorem rotationInvariant_measure_eq_of_radialPressure_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : RotationInvariant μ) (hν : RotationInvariant ν)
    {B C : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) (hC : ∀ᵐ w ∂ν, ‖w‖ ≤ C)
    (hH : radialLogPressure μ = radialLogPressure ν) : μ = ν := by
  apply compact_measure_eq_of_ae_potential_eq μ ν hB hC
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  rw [hμ.potential_eq_radialPressure hB hz, hν.potential_eq_radialPressure hC hz, hH]

end EllipticLaw.Section4
