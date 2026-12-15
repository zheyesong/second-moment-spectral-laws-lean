module

public import EllipticLaw.Section5.MarkedTreeBrownLimit
public import EllipticLaw.Section5.CommonBrownComparison

/-! # Corollary 5.2: random ESD convergence, including arbitrary dimension couplings -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000

variable (L : EntryLaw) (S : GeneralProfileSequence)
  (hDiff : VanishingMaxEntry S) (hAsym : AsymptoticallySymmetric S)
  (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
  {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
  (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
  (ha : ∀ n i, ‖a n i‖ ≤ A)
  {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
  (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
  (hlaw : ∀ n, Measure.map (X n) m = Measure.map (randomMatrix (S.S n))
    (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hDiff hAsym hMarked hM hA hRows hCols ha hX hlaw

theorem corollary52_ESD_inProbability : ∃ ν : ProbabilityMeasure ℂ,
    Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν) ∧
    TendstoInMeasure m (fun n ω => boundedLipschitzDist
      (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0) := by
  obtain ⟨ν, hWeak, _⟩ := corollary52_brown_limit S hDiff hAsym a hMarked hM hA hRows hCols ha
  refine ⟨ν, hWeak, ?_⟩
  simpa only [determinant_zeroMeasure_eq_empirical] using
    phase_zeros_inProbability_of_brown_limit L S hDiff
      (bounded_profile_rows_imply_log_tails S hM hRows)
      (fun n => determinantPhases (Fin (n + 1))) a (bounded_diagonal_mean_square a hA ha)
      m X hX hlaw ν hWeak

theorem corollary52_ESD_almostSure {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν) ∧
      ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω))
        atTop (nhds ν) := by
  obtain ⟨ν, hWeak, _⟩ := corollary52_brown_limit S hDiff hAsym a hMarked hM hA hRows hCols ha
  refine ⟨ν, hWeak, ?_⟩
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using
    phase_zeros_almostSure_of_brown_limit L S hDiff
      (bounded_profile_rows_imply_log_tails S hM hRows)
      (fun n => determinantPhases (Fin (n + 1))) a (bounded_diagonal_mean_square a hA ha)
      m X hX hlaw ν hWeak hB hβ hEntry

end EllipticLaw.Section5
