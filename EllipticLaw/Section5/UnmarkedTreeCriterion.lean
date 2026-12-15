module

public import EllipticLaw.Section5.MarkedTreeESDLimit
public import EllipticLaw.Section4.ScalarPressureTargetCriterion

/-! # Corollary 5.1 and the scalar identification of its radial limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem corollary51_brown_and_pressure (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hAsym : AsymptoticallySymmetric S)
    (hTree : TreeWeightConvergence S) {M : ℝ} (hM : 0 ≤ M)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M) :
    ∃ ν : ProbabilityMeasure ℂ, RotationInvariant (ν : Measure ℂ) ∧
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) ∧
      (∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t))) ∧
      (∀ q : ℝ, 0 < q → squaredRadiusDistribution (ν : Measure ℂ) q =
        derivWithin (radialLogPressure ν) (Set.Ici (Real.log q)) (Real.log q)) := by
  obtain ⟨ν, hWeak, hLogν, _⟩ := corollary52_brown_limit S hDiff hAsym (fun _ _ => 0)
    (unmarked_limits_give_zeroField_marked_limits S hTree) hM (le_refl (0 : ℝ)) hRows hCols
    (fun _ _ => by simp)
  have hRot := rotationInvariant_of_weak_tendsto _ ν
    (fun n => fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n)) hWeak
  exact ⟨ν, hRot, hWeak,
    (fockBrown_weak_target_iff_scalar_pressure S hDiff
      (bounded_profile_rows_imply_log_tails S hM hRows) ν hRot hLogν).mp hWeak,
    fun q hq => squared_radius_distribution_eq_rightDeriv (ν : Measure ℂ) hLogν hq⟩

theorem corollary51_ESD_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hAsym : AsymptoticallySymmetric S)
    (hTree : TreeWeightConvergence S) {M : ℝ} (hM : 0 ≤ M)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m = Measure.map (randomMatrix (S.S n))
      (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    ∃ ν : ProbabilityMeasure ℂ, RotationInvariant (ν : Measure ℂ) ∧
      TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω))
        (ν : Measure ℂ)) atTop (fun _ => 0) := by
  obtain ⟨ν, hWeak, hESD⟩ := corollary52_ESD_inProbability L S hDiff hAsym (fun _ _ => 0)
    (unmarked_limits_give_zeroField_marked_limits S hTree) hM (le_refl (0 : ℝ)) hRows hCols
    (fun _ _ => by simp) m X hX hlaw
  refine ⟨ν, rotationInvariant_of_weak_tendsto _ ν
    (fun n => fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n)) hWeak, ?_⟩
  simpa only [Matrix.diagonal_zero, zero_add] using hESD

theorem corollary51_ESD_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hAsym : AsymptoticallySymmetric S)
    (hTree : TreeWeightConvergence S) {M : ℝ} (hM : 0 ≤ M)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m = Measure.map (randomMatrix (S.S n))
      (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    ∃ ν : ProbabilityMeasure ℂ, RotationInvariant (ν : Measure ℂ) ∧
      ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν) := by
  obtain ⟨ν, hWeak, hESD⟩ := corollary52_ESD_almostSure L S hDiff hAsym (fun _ _ => 0)
    (unmarked_limits_give_zeroField_marked_limits S hTree) hM (le_refl (0 : ℝ)) hRows hCols
    (fun _ _ => by simp) m X hX hlaw hB hβ hEntry
  refine ⟨ν, rotationInvariant_of_weak_tendsto _ ν
    (fun n => fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n)) hWeak, ?_⟩
  simpa only [Matrix.diagonal_zero, zero_add] using hESD

end EllipticLaw.Section5
