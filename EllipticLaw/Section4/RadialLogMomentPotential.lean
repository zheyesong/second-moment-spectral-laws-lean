module

public import EllipticLaw.Section4.LogMomentCircleIntegrability

/-! # The exact radial potential formula without a compact-support assumption -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem RotationInvariant.potential_eq_radial_log_average_of_logmoment {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : RotationInvariant ν)
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {r : ℝ} (hr : 0 < r) :
    measureLogPotential ν (r : ℂ) = ∫ w, Real.log (max r ‖w‖) ∂ν := by
  have hh := circle_average_measure_potential_of_logmoment ν hLog hr
  have hConst : (fun θ => measureLogPotential ν (circleMap 0 r θ)) =
      (fun _ : ℝ => measureLogPotential ν (r : ℂ)) := funext (hν.potential_circleMap r)
  rw [hConst, integral_const, probReal_univ, one_smul] at hh
  exact hh

theorem RotationInvariant.radialPotentialPressure_eq_of_logmoment {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : RotationInvariant ν)
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    radialPotentialPressure ν = radialLogPressure ν := by
  funext t
  unfold radialPotentialPressure radialLogPressure
  simp_rw [radialPressureKernel_eq_twice_log_max]
  rw [integral_const_mul, hν.potential_eq_radial_log_average_of_logmoment hLog (Real.exp_pos (t / 2))]

theorem rotationInvariant_squared_radius_deriv_of_logmoment {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {q : ℝ} (hq : 0 < q) : ν.real {w : ℂ | ‖w‖ ^ 2 ≤ q} =
      derivWithin (radialPotentialPressure ν) (Set.Ici (Real.log q)) (Real.log q) := by
  rw [hν.radialPotentialPressure_eq_of_logmoment hLog]
  exact squared_radius_distribution_eq_rightDeriv ν hLog hq

theorem rotationInvariant_radial_deriv_atom_zero_of_logmoment {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    Tendsto (fun q : ℝ => derivWithin (radialPotentialPressure ν) (Set.Ici (Real.log q)) (Real.log q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν.real {0})) := by
  rw [hν.radialPotentialPressure_eq_of_logmoment hLog]
  exact radial_rightDeriv_tendsto_atom_zero ν hLog

end EllipticLaw.Section4
