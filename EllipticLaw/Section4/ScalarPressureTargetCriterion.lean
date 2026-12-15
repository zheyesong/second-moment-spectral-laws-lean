module
public import EllipticLaw.Section4.CircularPressureTarget
public import EllipticLaw.Section4.FockBrownPressureLimit

/-! # Pointwise scalar pressure convergence to a specified radial law -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem weak_tendsto_iff_pointwise_scalar_pressure_target (H : ℕ → ℝ → ℝ)
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ t, Tendsto (fun n => H n t - radialLogPressure (μ n) t) atTop (nhds 0))
    (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    Tendsto μ atTop (nhds ν) ↔ ∀ t, Tendsto (fun n => H n t) atTop (nhds (radialLogPressure ν t)) := by
  constructor
  · intro hWeak
    exact scalar_pressure_tendsto_of_weak H μ ν hWeak hRot hLog hTail hApprox
  · intro hLimit
    obtain ⟨κ, hWeak, hRotκ, hLogκ, hEq⟩ := weak_limit_of_pointwise_scalar_pressure H μ hRot hLog hTail hApprox
      (radialLogPressure ν) hLimit
    have hκ : κ = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      exact rotationInvariant_measure_eq_of_radialPressure_eq_of_logmoment
        (κ : Measure ℂ) (ν : Measure ℂ) hRotκ hRotν hLogκ hLogν hEq.symm
    rwa [hκ] at hWeak

theorem fockBrown_weak_target_iff_scalar_pressure (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S) (ν : ProbabilityMeasure ℂ)
    (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (fun _ => 0)
  have hRot (n : ℕ) := fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n)
  have hApprox := permanentPressure_fockBrown_tendsto S hDiff
    (row_tails_imply_bounded_log_row_average S hRows) (fun _ _ => 0)
  exact weak_tendsto_iff_pointwise_scalar_pressure_target (fun n => scalarPermanentPressure (S.S n)) μ ν hRot hLog
    (fockBrownMeasures_uniform_log_tails S hDiff hRows (fun _ _ => 0) zero_diagonal_mean_square_bounded)
    (scalar_permanent_pressure_pointwise_comparison S (fun n => (μ n : Measure ℂ)) hRot hLog hApprox) hRotν hLogν

theorem fockBrown_rescaled_weak_target_iff_scalar_pressure (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0)) (ν : ProbabilityMeasure ℂ)
    (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (fun _ => 0)
  have hRot (n : ℕ) := fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n)
  have hApprox := rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost (fun _ _ => 0)
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost (fun _ _ => 0)
    zero_diagonal_mean_square_bounded (fun n => (μ n : Measure ℂ)) hLog hApprox
  exact weak_tendsto_iff_pointwise_scalar_pressure_target (fun n => scalarPermanentPressure (S.S n)) μ ν hRot hLog hTail
    (scalar_permanent_pressure_pointwise_comparison S (fun n => (μ n : Measure ℂ)) hRot hLog hApprox) hRotν hLogν

end EllipticLaw.Section4
