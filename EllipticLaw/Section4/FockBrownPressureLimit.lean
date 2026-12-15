module
public import EllipticLaw.Section4.FockBrownRescaledPressureCriteria
public import EllipticLaw.Section4.FockBrownRandomPressureCriteria
public import EllipticLaw.Section4.PressureLimitLaplacian

/-! # A pressure limit identifies the limiting Brown law by the distributional Laplacian -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Distributions
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem fockBrown_pressure_limit_distributional_laplacian (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) :=
  permanent_pressure_limit_distributional_laplacian S hRows a hA
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n))
    (fun n => ⟨fockBrownSupportRadius (S.S n) (a n), fockBrownMeasure_ae_norm_le (S.S n) (S.nonneg n) (a n)⟩)
    (permanentPressure_fockBrown_tendsto S hDiff (row_tails_imply_bounded_log_row_average S hRows) a) g hg hLocal

theorem fockBrown_rescaled_pressure_limit_distributional_laplacian (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hApprox := rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost a
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA
    (fun n => (μ n : Measure ℂ)) hLog hApprox
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact local_pressure_limit_distributional_laplacian (fun n => permanentPressure (S.S n) (a n)) hp
    μ hLog hTail hApprox g hg hLocal

end EllipticLaw.Section4
