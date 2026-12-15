module

public import EllipticLaw.Section4.RadialPointwiseLimits

/-! # The scalar permanent criterion, conditional on the deterministic potential comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem zero_diagonal_mean_square_bounded :
    BddAbove (Set.range (fun n : ℕ => diagonalMeanSquare (fun _ : Fin (n + 1) => (0 : ℂ)))) := by
  refine ⟨0, ?_⟩
  rintro b ⟨n, rfl⟩
  simp only [diagonalMeanSquare, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_div, le_refl]

theorem scalar_permanent_pressure_criterion (S : GeneralProfileSequence) (hRows : HasLogarithmicRowTails S)
    (μ : ℕ → ProbabilityMeasure ℂ) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (fun _ => 0) (μ n) T) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  have hTail := uniformLogarithmicTails_of_row_tails_pressure S hRows (fun _ _ => 0)
    zero_diagonal_mean_square_bounded (fun n => (μ n : Measure ℂ)) hLog hApprox
  exact exists_weak_limit_iff_exists_pointwise_scalar_pressure (fun n => scalarPermanentPressure (S.S n))
    μ hRot hLog hTail (scalar_permanent_pressure_pointwise_comparison S (fun n => (μ n : Measure ℂ)) hRot hLog hApprox)

theorem scalar_permanent_limit_identifies_radial_law (S : GeneralProfileSequence)
    (hRows : HasLogarithmicRowTails S)
    (μ : ℕ → ProbabilityMeasure ℂ) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (fun _ => 0) (μ n) T) atTop (nhds 0))
    (H : ℝ → ℝ) (hLimit : ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t))) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) ∧ RotationInvariant (ν : Measure ℂ) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧ H = radialLogPressure ν ∧
      (∀ q : ℝ, 0 < q → (ν : Measure ℂ).real {w : ℂ | ‖w‖ ^ 2 ≤ q} =
        derivWithin H (Set.Ici (Real.log q)) (Real.log q)) ∧
      Tendsto (fun q : ℝ => derivWithin H (Set.Ici (Real.log q)) (Real.log q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ν : Measure ℂ).real {0})) := by
  have hTail := uniformLogarithmicTails_of_row_tails_pressure S hRows (fun _ _ => 0)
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

theorem scalar_permanent_pressure_criterion_after_rescaling (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (μ : ℕ → ProbabilityMeasure ℂ) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (fun _ => 0) (μ n) T) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost (fun _ _ => 0)
    zero_diagonal_mean_square_bounded (fun n => (μ n : Measure ℂ)) hLog hApprox
  exact exists_weak_limit_iff_exists_pointwise_scalar_pressure (fun n => scalarPermanentPressure (S.S n))
    μ hRot hLog hTail (scalar_permanent_pressure_pointwise_comparison S (fun n => (μ n : Measure ℂ)) hRot hLog hApprox)

end EllipticLaw.Section4
