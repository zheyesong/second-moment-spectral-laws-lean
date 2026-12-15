module

public import EllipticLaw.Section4.RotationInvariantPotential

/-! # The radial derivative formula for the actual logarithmic potential -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem compact_log_norm_square_integrable (ν : Measure ℂ) [IsFiniteMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν := by
  have hc : Continuous (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) := by
    have hg : Continuous (fun w : ℂ => 1 + ‖w‖ ^ 2) := by fun_prop
    exact hg.log (fun w => (show 0 < 1 + ‖w‖ ^ 2 by positivity).ne')
  have hi : IntegrableOn (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (Metric.closedBall (0 : ℂ) B) ν :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hc.continuousOn
  have he : ν.restrict (Metric.closedBall (0 : ℂ) B) = ν :=
    Measure.restrict_eq_self_of_ae_mem (hB.mono (fun w hw => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using! hw))
  simpa only [IntegrableOn, he] using! hi

theorem radialPressureKernel_eq_twice_log_max (t : ℝ) (w : ℂ) :
    radialPressureKernel t (‖w‖ ^ 2) = 2 * Real.log (max (Real.exp (t / 2)) ‖w‖) := by
  let r := Real.exp (t / 2)
  have hr : 0 < r := Real.exp_pos _
  have he : r ^ 2 = Real.exp t := by
    dsimp only [r]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq : (max r ‖w‖) ^ 2 = max (r ^ 2) (‖w‖ ^ 2) := by
    by_cases h : ‖w‖ ≤ r
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · have h' : r ≤ ‖w‖ := le_of_not_ge h
      rw [max_eq_right h', max_eq_right (pow_le_pow_left₀ hr.le h' 2)]
  unfold radialPressureKernel
  rw [← he, ← hsq, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rfl

def radialPotentialPressure (ν : Measure ℂ) (t : ℝ) : ℝ :=
  2 * measureLogPotential ν (Real.exp (t / 2) : ℂ)

theorem RotationInvariant.radialPotentialPressure_eq {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) :
    radialPotentialPressure ν = radialLogPressure ν := by
  funext t
  unfold radialPotentialPressure radialLogPressure
  simp_rw [radialPressureKernel_eq_twice_log_max]
  rw [integral_const_mul, hν.potential_eq_radial_log_average hB (Real.exp_pos (t / 2))]

theorem rotationInvariant_squared_radius_deriv {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {q : ℝ} (hq : 0 < q) :
    ν.real {w : ℂ | ‖w‖ ^ 2 ≤ q} =
      derivWithin (radialPotentialPressure ν) (Set.Ici (Real.log q)) (Real.log q) := by
  rw [hν.radialPotentialPressure_eq hB]
  exact squared_radius_distribution_eq_rightDeriv ν (compact_log_norm_square_integrable ν hB) hq

theorem rotationInvariant_radial_deriv_atom_zero {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) :
    Tendsto (fun q : ℝ => derivWithin (radialPotentialPressure ν) (Set.Ici (Real.log q)) (Real.log q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν.real {0})) := by
  rw [hν.radialPotentialPressure_eq hB]
  exact radial_rightDeriv_tendsto_atom_zero ν (compact_log_norm_square_integrable ν hB)

end EllipticLaw.Section4
