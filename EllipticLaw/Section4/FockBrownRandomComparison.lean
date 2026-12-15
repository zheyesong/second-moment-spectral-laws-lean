module

public import EllipticLaw.Section4.FockBrownComparisons
public import EllipticLaw.Section4.LogMomentPressureZeroComparison
public import EllipticLaw.Section4.MeanDistanceInProbability

/-! # Proposition 4.1 for the constructed actual-CFC Brown probability family

The comparison hypothesis is discharged. Only the paper's entry/profile/diagonal
and coupling hypotheses remain. Compact support of the comparison laws is not
needed: their proved logarithmic moments and tails suffice.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem fockBrown_mean_zero_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) atTop (nhds 0) := by
  let ν : ℕ → Measure ℂ := fun n => (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ)
  have hLog (n : ℕ) : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (ν n) :=
    fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hTight : UniformCutoffTight ν := uniformCutoffTight_of_logarithmic_tails ν hLog
    (fockBrownMeasures_uniform_log_tails S hDiff hRows a hA)
  exact logmoment_mean_zeroMeasure_comparison_of_pressure L S
    (PressureRescaling.ofLogRowTails S hDiff hRows) w a m X hX hlaw ν hLog hTight
    (permanentPressure_fockBrown_tendsto S hDiff (row_tails_imply_bounded_log_row_average S hRows) a)

theorem fockBrown_zero_comparison_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (fun _ => 0) := by
  exact mean_zeroMeasure_comparison_implies_inProbability w a m X hX
    (fun n => (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ))
    (fockBrown_mean_zero_comparison L S hDiff hRows w a hA m X hX hlaw)

theorem fockBrown_ae_zero_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (nhds 0) := by
  let ν : ℕ → Measure ℂ := fun n => (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ)
  have hLog (n : ℕ) : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) (ν n) :=
    fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hTight : UniformCutoffTight ν := uniformCutoffTight_of_logarithmic_tails ν hLog
    (fockBrownMeasures_uniform_log_tails S hDiff hRows a hA)
  exact logmoment_ae_zeroMeasure_comparison_of_pressure L S
    (PressureRescaling.ofLogRowTails S hDiff hRows) hB hβ hEntry w a m X hX hlaw ν hLog hTight
    (fun k => permanentPressure_fockBrown_tendsto S hDiff
      (row_tails_imply_bounded_log_row_average S hRows) a (k : ℝ))

theorem fockBrown_mean_empirical_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_mean_zero_comparison L S hDiff hRows (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw

theorem fockBrown_empirical_comparison_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (fun _ => 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_zero_comparison_inProbability L S hDiff hRows (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw

theorem fockBrown_ae_empirical_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_ae_zero_comparison L S hDiff hRows (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw hB hβ hEntry

end EllipticLaw.Section4
