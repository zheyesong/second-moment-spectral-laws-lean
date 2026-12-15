module

public import EllipticLaw.Section5.StochasticBrownLaw
public import EllipticLaw.Section5.PermanentalZeros

/-! # Theorem 1.6: permanental circular universality for diffuse doubly stochastic profiles

The proof gives the same conclusion for every prescribed sequence of unit
permutation phases. No independence across matrix sizes is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem stochastic_profile_row_tails (S : GeneralProfileSequence)
    (hRows : ∀ n i, ∑ j, S.S n i j = 1) : HasLogarithmicRowTails S := by
  apply bounded_average_variance_implies_row_tails S zero_le_one
  intro n
  simp only [rowVarianceSum, hRows, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul, Nat.cast_add, Nat.cast_one, le_refl]

variable (L : EntryLaw) (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S)
    (hRows : ∀ n i, ∑ j, S.S n i j = 1) (hCols : ∀ n j, ∑ i, S.S n i j = 1)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1)))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hDiff hRows hCols hX hlaw

theorem stochastic_phase_zeros_circular_mean :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (zeroMeasure (w n) (fun _ => 0) (X n ω)) circularProbabilityMeasure ∂m) atTop (nhds 0) := by
  have h := fockBrown_mean_zero_comparison L S hDiff (stochastic_profile_row_tails S hRows)
    w (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw
  simpa only [fun n => stochastic_fockBrownMeasure_eq_circular (S.S n) (S.nonneg n) (hRows n) (hCols n)] using h

theorem stochastic_phase_zeros_circular_inProbability :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (zeroMeasure (w n) (fun _ => 0) (X n ω)) circularProbabilityMeasure) atTop (fun _ => 0) := by
  have h := fockBrown_zero_comparison_inProbability L S hDiff (stochastic_profile_row_tails S hRows)
    w (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw
  simpa only [fun n => stochastic_fockBrownMeasure_eq_circular (S.S n) (S.nonneg n) (hRows n) (hCols n)] using h

theorem stochastic_phase_zeros_circular_almostSure
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => zeroProbabilityMeasure (w n) (fun _ => 0) (X n ω))
      atTop (nhds circularProbabilityMeasure) := by
  apply phase_zeros_almostSure_of_brown_limit L S hDiff (stochastic_profile_row_tails S hRows)
    w (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw circularProbabilityMeasure
    ?_ hB hβ hEntry
  simpa only [fun n => stochastic_fockBrownMeasure_eq_circular (S.S n) (S.nonneg n) (hRows n) (hCols n)] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => circularProbabilityMeasure) atTop (nhds circularProbabilityMeasure))

theorem theorem16_mean_boundedLipschitz :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (zeroMeasure (permanentPhases _) (fun _ => 0) (X n ω)) circularProbabilityMeasure ∂m) atTop (nhds 0) :=
  stochastic_phase_zeros_circular_mean L S hDiff hRows hCols (fun _ => permanentPhases _) m X hX hlaw

theorem theorem16_inProbability :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (zeroMeasure (permanentPhases _) (fun _ => 0) (X n ω)) circularProbabilityMeasure) atTop (fun _ => 0) :=
  stochastic_phase_zeros_circular_inProbability L S hDiff hRows hCols (fun _ => permanentPhases _) m X hX hlaw

theorem theorem16_almostSure
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => zeroProbabilityMeasure (permanentPhases _) (fun _ => 0) (X n ω))
      atTop (nhds circularProbabilityMeasure) :=
  stochastic_phase_zeros_circular_almostSure L S hDiff hRows hCols (fun _ => permanentPhases _) m X hX hlaw hB hβ hEntry

end EllipticLaw.Section5
