module

public import EllipticLaw.Section5.RescaledCommonBrownComparison

/-! # The literal Proposition 5.5 under vanishing-cost rescaling -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hr hc hDiff hRows hCost hA hX hlaw

theorem rescaled_proposition55_mean_comparison :
    Tendsto (fun n =>
      (∫ ω, boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) +
      ∫ ω, boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) ∂m) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    rescaled_common_brown_mean_comparison L S r c hr hc hDiff hRows hCost (fun _ => permanentPhases _)
      (fun _ => determinantPhases _) a hA m X hX hlaw

theorem rescaled_proposition55_almostSure_comparison
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m,
      Tendsto (fun n => boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (nhds 0) ∧
      Tendsto (fun n => boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    rescaled_common_brown_ae_comparison L S r c hr hc hDiff hRows hCost (fun _ => permanentPhases _)
      (fun _ => determinantPhases _) a hA m X hX hlaw hB hβ hEntry

theorem rescaled_proposition55_common_limit_inProbability (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν)) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (zeroMeasure (permanentPhases _) (a n) (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0) ∧
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0) := by
  constructor
  · exact rescaled_phase_zeros_inProbability_of_brown_limit L S r c hr hc hDiff hRows hCost
      (fun _ => permanentPhases _) a hA m X hX hlaw ν hν
  · simpa only [determinant_zeroMeasure_eq_empirical] using!
      rescaled_phase_zeros_inProbability_of_brown_limit L S r c hr hc hDiff hRows hCost
        (fun _ => determinantPhases _) a hA m X hX hlaw ν hν

theorem rescaled_proposition55_common_limit_almostSure (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m,
      Tendsto (fun n => zeroProbabilityMeasure (permanentPhases _) (a n) (X n ω)) atTop (nhds ν) ∧
      Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω)) atTop (nhds ν) := by
  have hp := rescaled_phase_zeros_almostSure_of_brown_limit L S r c hr hc hDiff hRows hCost
    (fun _ => permanentPhases _) a hA m X hX hlaw ν hν hB hβ hEntry
  have hd := rescaled_phase_zeros_almostSure_of_brown_limit L S r c hr hc hDiff hRows hCost
    (fun _ => determinantPhases _) a hA m X hX hlaw ν hν hB hβ hEntry
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using! hp.and hd

end EllipticLaw.Section5
