module

public import EllipticLaw.Section4.RotationInvariantWeakLimit

/-! # Weak convergence and logarithmic tails give pointwise radial-pressure convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem radial_pressure_lift_ae (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hRotμ : RotationInvariant μ) (hRotν : RotationInvariant ν)
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    (fun z => radialLogPressure μ (squaredLogRadius z) - radialLogPressure ν (squaredLogRadius z)) =ᵐ[
      (volume : Measure ℂ)] (fun z => 2 * (measureLogPotential μ z - measureLogPotential ν z)) := by
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  rw [hRotμ.radialPressure_at_squaredLogRadius hLogμ hz, hRotν.radialPressure_at_squaredLogRadius hLogν hz]
  ring

theorem radial_pressure_lift_locally_integrable (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hRotμ : RotationInvariant μ) (hRotν : RotationInvariant ν)
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    PlanarLocallyIntegrable (fun z => radialLogPressure μ (squaredLogRadius z) - radialLogPressure ν (squaredLogRadius z)) := by
  intro T
  exact (((logmoment_measureLogPotential_local_integrable μ hLogμ T).sub
    (logmoment_measureLogPotential_local_integrable ν hLogν T)).const_mul 2).congr
    (ae_restrict_of_ae (radial_pressure_lift_ae μ ν hRotμ hRotν hLogμ hLogν).symm)

theorem radial_pressure_lift_local_distance (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hRotμ : RotationInvariant μ) (hRotν : RotationInvariant ν)
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (T : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) T,
      |radialLogPressure μ (squaredLogRadius z) - radialLogPressure ν (squaredLogRadius z)|) =
      2 * localPotentialDistance μ ν T := by
  have he : (fun z => |radialLogPressure μ (squaredLogRadius z) - radialLogPressure ν (squaredLogRadius z)|) =ᵐ[
      (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)]
      (fun z => 2 * |measureLogPotential μ z - measureLogPotential ν z|) := by
    filter_upwards [ae_restrict_of_ae (radial_pressure_lift_ae μ ν hRotμ hRotν hLogμ hLogν)] with z hz
    rw [hz, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_congr_ae he, integral_const_mul]
  rfl

theorem radialLogPressure_tendsto_of_local_potential_distance
    (μ : ℕ → Measure ℂ) (ν : Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hRotμ : ∀ n, RotationInvariant (μ n)) (hRotν : RotationInvariant ν)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hLocal : ∀ T, Tendsto (fun n => localPotentialDistance (μ n) ν T) atTop (nhds 0)) (t : ℝ) :
    Tendsto (fun n => radialLogPressure (μ n) t) atTop (nhds (radialLogPressure ν t)) := by
  have hDiff := radial_lipschitz_pointwise_difference_of_local_L1
    (fun n => radialLogPressure (μ n)) (fun _ => radialLogPressure ν)
    (fun n => radialLogPressure_lipschitz (μ n) (hLogμ n)) (fun _ => radialLogPressure_lipschitz ν hLogν)
    (fun n => radial_pressure_lift_locally_integrable (μ n) ν (hRotμ n) hRotν (hLogμ n) hLogν) (fun T => ?_) t
  · simpa only [sub_add_cancel, zero_add] using! hDiff.add_const (radialLogPressure ν t)
  · simp_rw [radial_pressure_lift_local_distance _ _ (hRotμ _) hRotν (hLogμ _) hLogν]
    simpa only [mul_zero] using! (hLocal T).const_mul 2

theorem radialLogPressure_tendsto_of_weak (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ))) (t : ℝ) :
    Tendsto (fun n => radialLogPressure (μ n) t) atTop (nhds (radialLogPressure ν t)) :=
  radialLogPressure_tendsto_of_local_potential_distance (fun n => (μ n : Measure ℂ)) (ν : Measure ℂ)
    hRot (rotationInvariant_of_weak_tendsto μ ν hRot hWeak) hLog
    (weak_limit_logmoment_integrable μ ν hWeak hLog hTail)
    (weak_localPotentialDistance_tendsto_of_uniform_logarithmic_tails μ ν hWeak hLog hTail) t

end EllipticLaw.Section4
