module

public import EllipticLaw.Section5.CommonBrownComparison

/-! # The permanental polynomial and the literal conclusions of Proposition 5.5 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permanentalPolynomial (a : ι → ℂ) (X : Matrix ι ι ℂ) : Polynomial ℂ :=
  phasePolynomial (permanentPhases ι) a X

theorem permanentalPolynomial_eval (a : ι → ℂ) (X : Matrix ι ι ℂ) (z : ℂ) :
    (permanentalPolynomial a X).eval z = Matrix.permanent (shiftedMatrix a X z) := by
  exact (phasePolynomial_eval (permanentPhases ι) a X z).trans (permanentPhases_sum _)

theorem permanentalPolynomial_monic (a : ι → ℂ) (X : Matrix ι ι ℂ) :
    (permanentalPolynomial a X).Monic := phasePolynomial_monic _ _ _

theorem permanentalPolynomial_natDegree (a : ι → ℂ) (X : Matrix ι ι ℂ) :
    (permanentalPolynomial a X).natDegree = Fintype.card ι := phasePolynomial_natDegree _ _ _

variable (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hDiff hRows hA hX hlaw

theorem proposition55_mean_comparison :
    Tendsto (fun n =>
      (∫ ω, boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) +
      ∫ ω, boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) ∂m) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    common_brown_mean_comparison L S hDiff hRows (fun _ => permanentPhases _)
      (fun _ => determinantPhases _) a hA m X hX hlaw

theorem proposition55_almostSure_comparison
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m,
      Tendsto (fun n => boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (nhds 0) ∧
      Tendsto (fun n => boundedLipschitzDist (zeroMeasure (permanentPhases _) (a n) (X n ω))
        (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    common_brown_ae_comparison L S hDiff hRows (fun _ => permanentPhases _)
      (fun _ => determinantPhases _) a hA m X hX hlaw hB hβ hEntry

theorem proposition55_common_limit_inProbability (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν)) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (zeroMeasure (permanentPhases _) (a n) (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0) ∧
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0) := by
  constructor
  · exact phase_zeros_inProbability_of_brown_limit L S hDiff hRows
      (fun _ => permanentPhases _) a hA m X hX hlaw ν hν
  · simpa only [determinant_zeroMeasure_eq_empirical] using!
      phase_zeros_inProbability_of_brown_limit L S hDiff hRows
        (fun _ => determinantPhases _) a hA m X hX hlaw ν hν

theorem proposition55_common_limit_almostSure (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m,
      Tendsto (fun n => zeroProbabilityMeasure (permanentPhases _) (a n) (X n ω)) atTop (nhds ν) ∧
      Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω)) atTop (nhds ν) := by
  have hp := phase_zeros_almostSure_of_brown_limit L S hDiff hRows
    (fun _ => permanentPhases _) a hA m X hX hlaw ν hν hB hβ hEntry
  have hd := phase_zeros_almostSure_of_brown_limit L S hDiff hRows
    (fun _ => determinantPhases _) a hA m X hX hlaw ν hν hB hβ hEntry
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using! hp.and hd

end EllipticLaw.Section5
