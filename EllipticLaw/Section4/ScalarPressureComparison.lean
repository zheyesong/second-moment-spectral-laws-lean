module

public import EllipticLaw.Section4.RadialLipschitzComparison

/-! # The actual permanent pressure agrees pointwise with a radial comparison pressure -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem scalarPermanentPressure_at_squaredLogRadius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) {z : ℂ} (hz : z ≠ 0) :
    scalarPermanentPressure S (squaredLogRadius z) = 2 * permanentPressure S (fun _ => 0) z := by
  rw [scalarPermanentPressure_eq_twice_pressure]
  congr 1
  apply permanentPressure_zero_diagonal_radial
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_half_squaredLogRadius hz

theorem RotationInvariant.radialPressure_at_squaredLogRadius {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : RotationInvariant ν)
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {z : ℂ} (hz : z ≠ 0) :
    radialLogPressure ν (squaredLogRadius z) = 2 * measureLogPotential ν z := by
  have hh := hν.potential_eq_radialPressure_of_logmoment hLog hz
  change measureLogPotential ν z = radialLogPressure ν (squaredLogRadius z) / 2 at hh
  linarith

theorem scalar_permanent_pressure_pointwise_comparison (S : GeneralProfileSequence)
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hRot : ∀ n, RotationInvariant (ν n))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (fun _ => 0) (ν n) T) atTop (nhds 0))
    (t : ℝ) : Tendsto (fun n => scalarPermanentPressure (S.S n) t - radialLogPressure (ν n) t) atTop (nhds 0) := by
  let F := fun n z => scalarPermanentPressure (S.S n) (squaredLogRadius z) - radialLogPressure (ν n) (squaredLogRadius z)
  have hEq (n : ℕ) : F n =ᵐ[(volume : Measure ℂ)]
      (fun z => 2 * (permanentPressure (S.S n) (fun _ => 0) z - measureLogPotential (ν n) z)) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    dsimp only [F]
    rw [scalarPermanentPressure_at_squaredLogRadius (S.S n) hz,
      (hRot n).radialPressure_at_squaredLogRadius (hLog n) hz]
    ring
  have hi (n : ℕ) : PlanarLocallyIntegrable (F n) := by
    intro T
    have hp : IntegrableOn (permanentPressure (S.S n) (fun _ => 0)) (Metric.closedBall (0 : ℂ) T) :=
      (permanentPressure_integrableOn_ball (S.S n) (fun _ => 0) (S.nonneg n) (T + 1)).mono_set
        (Metric.closedBall_subset_ball (by linarith))
    exact ((hp.sub (logmoment_measureLogPotential_local_integrable (ν n) (hLog n) T)).const_mul 2).congr
      (ae_restrict_of_ae (hEq n).symm)
  have hIntegral (n : ℕ) (T : ℝ) : (∫ z in Metric.closedBall (0 : ℂ) T, |F n z|) =
      2 * pressurePotentialDistance (S.S n) (fun _ => 0) (ν n) T := by
    have he : (fun z => |F n z|) =ᵐ[(volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)]
        (fun z => 2 * |permanentPressure (S.S n) (fun _ => 0) z - measureLogPotential (ν n) z|) := by
      filter_upwards [ae_restrict_of_ae (hEq n)] with z hz
      rw [hz, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [integral_congr_ae he, integral_const_mul]
    rfl
  apply radial_lipschitz_pointwise_difference_of_local_L1 _ _
    (fun n => scalarPermanentPressure_lipschitz (S.S n) (S.nonneg n))
    (fun n => radialLogPressure_lipschitz (ν n) (hLog n)) hi _ t
  intro T
  change Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) T, |F n z|) atTop (nhds 0)
  simp_rw [hIntegral]
  simpa only [mul_zero] using! (hApprox T).const_mul 2

end EllipticLaw.Section4
