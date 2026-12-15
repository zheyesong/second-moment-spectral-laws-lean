module

public import EllipticLaw.Section4.ZeroMeasurePressureCriterion

/-! # The local pressure criterion after rescaling with vanishing logarithmic cost -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem rescaled_zero_measure_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂(ν n : Measure ℂ), ‖z‖ ≤ B)
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    (∃ κ : ProbabilityMeasure ℂ, TendstoInMeasure m
      (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (κ : Measure ℂ)) atTop (fun _ => 0)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  have hLog (n : ℕ) : Integrable (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) (ν n) := by
    obtain ⟨B, hB⟩ := hν n
    exact compact_log_norm_square_integrable (ν n : Measure ℂ) hB
  have hComp := mean_zeroMeasure_of_rescaled_pressure L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw
    (fun n => (ν n : Measure ℂ)) hν hApprox
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact random_pressure_inProbability_criterion m (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ) ν hComp hLog
    (uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA (fun n => (ν n : Measure ℂ)) hLog hApprox)
    (fun n => permanentPressure (S.S n) (a n)) hp hApprox

theorem rescaled_zero_measure_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hν : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂(ν n : Measure ℂ), ‖z‖ ≤ C)
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    (∃ κ : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m,
      Tendsto (fun n => zeroProbabilityMeasure (w n) (a n) (X n ω)) atTop (nhds κ)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  have hLog (n : ℕ) : Integrable (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) (ν n) := by
    obtain ⟨C, hC⟩ := hν n
    exact compact_log_norm_square_integrable (ν n : Measure ℂ) hC
  have hComp := ae_zeroMeasure_of_rescaled_pressure L S r c hr hc hDiff hRows hCost hB hβ hEntry w a hA m X hX hlaw
    (fun n => (ν n : Measure ℂ)) hν hApprox
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact random_pressure_almostSure_criterion m (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)) ν hComp hLog
    (uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA (fun n => (ν n : Measure ℂ)) hLog hApprox)
    (fun n => permanentPressure (S.S n) (a n)) hp hApprox

end EllipticLaw.Section4
