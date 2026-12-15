module

public import EllipticLaw.Section4.ComposedPressureRescaling

/-! # General-profile zero-measure transfer under the paper's concrete hypotheses

All probabilistic, rescaling and tightness inputs are discharged here. The
deterministic pressure/potential approximation remains an explicit hypothesis;
its Brown-measure specialization is still a separate unproved part of Section 4.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem mean_zeroMeasure_of_row_tails_pressure (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ B)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n) ∂m)
      atTop (nhds 0) :=
  mean_zeroMeasure_comparison_of_pressure L S (PressureRescaling.ofLogRowTails S hDiff hRows)
    w a m X hX hlaw ν hν (uniformCutoffTight_of_row_tails_pressure S hRows a hA ν hν hPressure) hPressure

theorem ae_zeroMeasure_of_row_tails_pressure (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ C)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n))
      atTop (nhds 0) :=
  ae_zeroMeasure_comparison_of_pressure L S (PressureRescaling.ofLogRowTails S hDiff hRows)
    hB hβ hEntry w a m X hX hlaw ν hν
    (uniformCutoffTight_of_row_tails_pressure S hRows a hA ν hν hPressure) (fun k => hPressure (k : ℝ))

theorem mean_zeroMeasure_of_rescaled_pressure (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ B)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n) ∂m)
      atTop (nhds 0) := by
  let D := PressureRescaling.ofRescaledRowTails S r c hr hc hDiff hRows hCost.bddAbove_range
  exact mean_zeroMeasure_comparison_of_pressure L S D w a m X hX hlaw ν hν
    (uniformCutoffTight_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA ν hν hPressure) hPressure

theorem ae_zeroMeasure_of_rescaled_pressure (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ C)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n))
      atTop (nhds 0) := by
  let D := PressureRescaling.ofRescaledRowTails S r c hr hc hDiff hRows hCost.bddAbove_range
  exact ae_zeroMeasure_comparison_of_pressure L S D hB hβ hEntry w a m X hX hlaw ν hν
    (uniformCutoffTight_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA ν hν hPressure)
    (fun k => hPressure (k : ℝ))

end EllipticLaw.Section4
