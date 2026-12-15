module

public import EllipticLaw.Abstract.FreeCircularFamily
public import EllipticLaw.Section4.MainBrownComparisonTests

/-! # Theorem 1.3 for arbitrary free circular realizations in every dimension -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
  [∀ n, PartialOrder (A n)] [∀ n, StarOrderedRing (A n)]

theorem abstract_theorem13_bounded_test_mean
    (R : (n : ℕ) → FreeCircularFamily (Fin (n + 1) × Fin (n + 1)) (A n))
    (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (Section4.randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) -
      ∫ z, f z ∂freeFamilyBrownMeasure (R n) (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  simp_rw [freeFamilyBrownMeasure_eq_fock]
  exact theorem13_bounded_test_mean L S hDiff hC hVar a hA m X hX hlaw f

theorem abstract_theorem13_bounded_test_inProbability
    (R : (n : ℕ) → FreeCircularFamily (Fin (n + 1) × Fin (n + 1)) (A n))
    (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (Section4.randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω =>
      (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) -
      ∫ z, f z ∂freeFamilyBrownMeasure (R n) (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  simp_rw [freeFamilyBrownMeasure_eq_fock]
  exact theorem13_bounded_test_inProbability L S hDiff hC hVar a hA m X hX hlaw f

theorem abstract_theorem13_bounded_test_almostSure
    (R : (n : ℕ) → FreeCircularFamily (Fin (n + 1) × Fin (n + 1)) (A n))
    (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (Section4.randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n =>
        (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) -
        ∫ z, f z ∂freeFamilyBrownMeasure (R n) (S.S n) (S.nonneg n) (a n)) atTop (nhds 0) := by
  simp_rw [freeFamilyBrownMeasure_eq_fock]
  exact theorem13_bounded_test_almostSure L S hDiff hC hVar a hA m X hX hlaw hB hβ hEntry

end EllipticLaw.Abstract
