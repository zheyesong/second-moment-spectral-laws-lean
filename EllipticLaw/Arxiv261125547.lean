module

public import EllipticLaw.Section5.PermanentalCircularLaw
public import EllipticLaw.Section4.MainBrownComparisonTests

/-! # Theorem 1.1 of arXiv:2611.25547v1

The circular-law conclusion of Section 2 is obtained from the general-profile
comparison of the current Section 3 and the exact circular Brown measure of
each doubly stochastic finite profile. Existing `Section4` and `Section5`
module names refer to the earlier manuscript numbering.

The independent-entry law only satisfies the planar Dini condition. No
symmetry of the variance profile, bounded density, fourth moment, or
independence across dimensions is assumed. The almost-sure conclusion adds
the power small-ball hypothesis (1.2), exactly as in the paper.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators

namespace EllipticLaw.Arxiv261125547
open EllipticLaw.Section4 EllipticLaw.Section5

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S)
    (hRows : ∀ n i, ∑ j, S.S n i j = 1)
    (hCols : ∀ n j, ∑ i, S.S n i j = 1)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n))
        (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hDiff hRows hCols hX hlaw

/-- Mean bounded-Lipschitz convergence, strengthening Theorem 1.1(1). -/
theorem theorem11_mean_boundedLipschitz :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (empiricalEigenvalueMeasure (X n ω))
      (circularProbabilityMeasure : Measure ℂ) ∂m) atTop (nhds 0) := by
  have h := stochastic_phase_zeros_circular_mean L S hDiff hRows hCols
    (fun _ => determinantPhases _) m X hX hlaw
  simpa only [determinant_zeroMeasure_eq_empirical,
    Matrix.diagonal_zero, zero_add] using h

/-- Theorem 1.1(1), with weak convergence in probability expressed by its metric. -/
theorem theorem11_inProbability :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (empiricalEigenvalueMeasure (X n ω))
      (circularProbabilityMeasure : Measure ℂ)) atTop (fun _ => 0) := by
  have h := stochastic_phase_zeros_circular_inProbability L S hDiff hRows hCols
    (fun _ => determinantPhases _) m X hX hlaw
  simpa only [determinant_zeroMeasure_eq_empirical,
    Matrix.diagonal_zero, zero_add] using h

/-- Theorem 1.1(2), in the weak topology on probability measures. -/
theorem theorem11_almostSure
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω))
      atTop (nhds circularProbabilityMeasure) := by
  have h := stochastic_phase_zeros_circular_almostSure L S hDiff hRows hCols
    (fun _ => determinantPhases _) m X hX hlaw hB hβ hEntry
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical,
    Matrix.diagonal_zero, zero_add] using h

/-- Theorem 1.1(1) for any bounded continuous test function. -/
theorem theorem11_bounded_test_inProbability (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω =>
      (∫ z, f z ∂empiricalEigenvalueMeasure (X n ω)) -
        ∫ z, f z ∂circularProbabilityMeasure) atTop (fun _ => 0) := by
  have h := fockBrown_bounded_test_empirical_inProbability L S hDiff
    (stochastic_profile_row_tails S hRows) (fun _ _ => 0)
    zero_diagonal_mean_square_bounded m X hX hlaw f
  simpa only [Matrix.diagonal_zero, zero_add,
    fun n => stochastic_fockBrownMeasure_eq_circular (S.S n) (S.nonneg n)
      (hRows n) (hCols n)] using h

/-- Theorem 1.1(2) on one event for all bounded continuous test functions. -/
theorem theorem11_bounded_test_almostSure
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂empiricalEigenvalueMeasure (X n ω)) -
        ∫ z, f z ∂circularProbabilityMeasure) atTop (nhds 0) := by
  have h := fockBrown_bounded_test_empirical_almostSure L S hDiff
    (stochastic_profile_row_tails S hRows) (fun _ _ => 0)
    zero_diagonal_mean_square_bounded m X hX hlaw hB hβ hEntry
  simpa only [Matrix.diagonal_zero, zero_add,
    fun n => stochastic_fockBrownMeasure_eq_circular (S.S n) (S.nonneg n)
      (hRows n) (hCols n)] using h

end EllipticLaw.Arxiv261125547
