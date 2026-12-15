module

public import EllipticLaw.Section4.FockBrownRescalingComparison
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

theorem fockBrown_rescaled_mean_zero_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) atTop (nhds 0) := by
  exact mean_zeroMeasure_of_rescaled_pressure L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw
    (fun n => (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ))
    (fun n => ⟨fockBrownSupportRadius (S.S n) (a n), fockBrownMeasure_ae_norm_le (S.S n) (S.nonneg n) (a n)⟩)
    (rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost a)

theorem fockBrown_rescaled_zero_comparison_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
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
    (fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw)

theorem fockBrown_rescaled_ae_zero_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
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
  exact ae_zeroMeasure_of_rescaled_pressure L S r c hr hc hDiff hRows hCost hB hβ hEntry w a hA m X hX hlaw
    (fun n => (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ))
    (fun n => ⟨fockBrownSupportRadius (S.S n) (a n), fockBrownMeasure_ae_norm_le (S.S n) (S.nonneg n) (a n)⟩)
    (rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost a)

theorem fockBrown_rescaled_mean_empirical_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw

theorem fockBrown_rescaled_empirical_comparison_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (fun _ => 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_rescaled_zero_comparison_inProbability L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw

theorem fockBrown_rescaled_ae_empirical_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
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
    fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw hB hβ hEntry

end EllipticLaw.Section4
