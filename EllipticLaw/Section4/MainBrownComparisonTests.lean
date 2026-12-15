module
public import EllipticLaw.Section4.FockBrownBoundedTests

/-! # Theorem 1.3 and Corollary 1.5: the bounded-continuous test statements proved in Section 4 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem theorem13_bounded_test_mean (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  exact fockBrown_bounded_test_empirical_mean L S hDiff (bounded_average_variance_implies_row_tails S hC hVar) a hA m X hX hlaw f

theorem theorem13_bounded_test_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  exact fockBrown_bounded_test_empirical_inProbability L S hDiff (bounded_average_variance_implies_row_tails S hC hVar) a hA m X hX hlaw f

theorem theorem13_bounded_test_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds 0) := by
  exact fockBrown_bounded_test_empirical_almostSure L S hDiff (bounded_average_variance_implies_row_tails S hC hVar) a hA m X hX hlaw hB hβ hEntry

theorem corollary15_bounded_test_mean (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_bounded_test_empirical_mean L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw f

theorem corollary15_bounded_test_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_bounded_test_empirical_inProbability L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw f

theorem corollary15_bounded_test_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_bounded_test_empirical_almostSure L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw hB hβ hEntry

end EllipticLaw.Section4
