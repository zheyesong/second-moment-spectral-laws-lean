module

public import EllipticLaw.Section4.RandomPressureCriterion

/-! # The actual zero-measure pressure criterion, with deterministic comparison explicit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem random_zero_probability_distance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : PermutationPhases ι) (a : ι → ℂ) {X : Ω → Matrix ι ι ℂ} (hX : Measurable X)
    (κ : ProbabilityMeasure ℂ) :
    Measurable (fun ω => boundedLipschitzDist (zeroProbabilityMeasure w a (X ω) : Measure ℂ) (κ : Measure ℂ)) := by
  have hPair : Measurable (fun ω => (a, X ω)) := measurable_const.prodMk hX
  change Measurable ((fun p : (ι → ℂ) × Matrix ι ι ℂ => boundedLipschitzDist (zeroMeasure w p.1 p.2) (κ : Measure ℂ)) ∘
    (fun ω => (a, X ω)))
  exact (measurable_boundedLipschitzDist_zeroMeasure w κ).comp hPair

theorem zero_measure_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  have hComp := mean_zeroMeasure_of_row_tails_pressure L S hDiff hRows w a hA m X hX hlaw
    (fun n => (ν n : Measure ℂ)) hν hApprox
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact random_pressure_inProbability_criterion m (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ) ν hComp hLog
    (uniformLogarithmicTails_of_row_tails_pressure S hRows a hA (fun n => (ν n : Measure ℂ)) hLog hApprox)
    (fun n => permanentPressure (S.S n) (a n)) hp hApprox

theorem zero_measure_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  have hComp := ae_zeroMeasure_of_row_tails_pressure L S hDiff hRows hB hβ hEntry w a hA m X hX hlaw
    (fun n => (ν n : Measure ℂ)) hν hApprox
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact random_pressure_almostSure_criterion m (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)) ν hComp hLog
    (uniformLogarithmicTails_of_row_tails_pressure S hRows a hA (fun n => (ν n : Measure ℂ)) hLog hApprox)
    (fun n => permanentPressure (S.S n) (a n)) hp hApprox

end EllipticLaw.Section4
