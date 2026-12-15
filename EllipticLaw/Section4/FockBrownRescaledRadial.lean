module
public import EllipticLaw.Section4.FockBrownRescalingComparison
public import EllipticLaw.Section4.FockBrownRadial

/-! # Scalar and radial pressure criteria after a vanishing-cost variance rescaling -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem fockBrown_rescaled_scalar_permanent_criterion (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) :=
  scalar_permanent_pressure_criterion_after_rescaling S r c hr hc hRows hCost
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0))
    (fun n => fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n))
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (fun _ => 0))
    (rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost (fun _ _ => 0))

theorem fockBrown_rescaled_scalar_limit_identifies_radial_law (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (H : ℝ → ℝ) (hLimit : ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t))) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) ∧
      RotationInvariant (ν : Measure ℂ) ∧ Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      H = radialLogPressure ν ∧
      (∀ q : ℝ, 0 < q → (ν : Measure ℂ).real {w : ℂ | ‖w‖^2 ≤ q} =
        derivWithin H (Set.Ici (Real.log q)) (Real.log q)) ∧
      Tendsto (fun q : ℝ => derivWithin H (Set.Ici (Real.log q)) (Real.log q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ν : Measure ℂ).real {0})) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (fun _ => 0)
  have hRot (n : ℕ) := fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n)
  have hApprox := rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost (fun _ _ => 0)
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost (fun _ _ => 0)
    zero_diagonal_mean_square_bounded (fun n => (μ n : Measure ℂ)) hLog hApprox
  obtain ⟨ν, hWeak, hRotν, hLogν, hH⟩ := weak_limit_of_pointwise_scalar_pressure
    (fun n => scalarPermanentPressure (S.S n)) μ hRot hLog hTail
    (scalar_permanent_pressure_pointwise_comparison S (fun n => (μ n : Measure ℂ)) hRot hLog hApprox) H hLimit
  refine ⟨ν, hWeak, hRotν, hLogν, hH, ?_, ?_⟩
  · intro q hq
    rw [hH]
    exact squared_radius_distribution_eq_rightDeriv (ν : Measure ℂ) hLogν hq
  · rw [hH]
    exact radial_rightDeriv_tendsto_atom_zero (ν : Measure ℂ) hLogν

end EllipticLaw.Section4
