module

public import EllipticLaw.Section4.LogPotentialDistributionalLaplacian
public import EllipticLaw.Section4.PressureLimitRecovery

/-! # A local pressure limit identifies its limit measure by the classical Laplacian -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem local_pressure_limit_distributional_laplacian (p : ℕ → ℂ → ℝ)
    (hp : ∀ n, PlanarLocallyIntegrable (p n)) (μ : ℕ → ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (μ n)) T) atTop (nhds 0))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g) (hLocal : TendstoPlanarLocalL1 p g) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  obtain ⟨ν, hWeak, hLogν, hEq⟩ := weak_limit_of_local_pressure_limit p hp μ hLogμ hTail hApprox g hg hLocal
  exact ⟨ν, hWeak, hLogν, hEq, logPotential_ae_distributional_laplacian (ν : Measure ℂ) hLogν g hEq⟩

theorem permanent_pressure_limit_distributional_laplacian (S : GeneralProfileSequence)
    (hRows : HasLogarithmicRowTails S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (μ : ℕ → ProbabilityMeasure ℂ)
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ B)
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (μ n) T) atTop (nhds 0))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  have hLogμ (n : ℕ) : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n) := by
    obtain ⟨B, hB⟩ := hμ n
    exact compact_log_norm_square_integrable (μ n : Measure ℂ) hB
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  have hTail := uniformLogarithmicTails_of_row_tails_pressure S hRows a hA
    (fun n => (μ n : Measure ℂ)) hLogμ hApprox
  exact local_pressure_limit_distributional_laplacian (fun n => permanentPressure (S.S n) (a n)) hp
    μ hLogμ hTail hApprox g hg hLocal

end EllipticLaw.Section4
