module

public import EllipticLaw.Section4.RescaledZeroMeasurePressureCriterion

/-! # The local permanent criterion for the actual empirical eigenvalue measures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem empirical_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂(ν n : Measure ℂ), ‖z‖ ≤ B)
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    (∃ κ : ProbabilityMeasure ℂ, TendstoInMeasure m
      (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (κ : Measure ℂ)) atTop (fun _ => 0)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    zero_measure_inProbability_pressure_criterion L S hDiff hRows (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw ν hν hApprox

theorem empirical_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hν : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂(ν n : Measure ℂ), ‖z‖ ≤ C)
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    (∃ κ : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m,
      Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω)) atTop (nhds κ)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using!
    zero_measure_almostSure_pressure_criterion L S hDiff hRows hB hβ hEntry
      (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw ν hν hApprox

end EllipticLaw.Section4
