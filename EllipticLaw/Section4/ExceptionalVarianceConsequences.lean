module
public import EllipticLaw.Section4.ExceptionalVarianceSequence
public import EllipticLaw.Section4.FockBrownRescaledPressureCriteria
public import EllipticLaw.Section4.FockBrownRescaledRadial

/-! # Corollary 1.5: the full-profile Brown comparison and pressure criteria for exceptional variances -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem exceptional_variance_mean_zero_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) atTop (nhds 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff' hRows' hCost'' w a hA m X hX hlaw

theorem exceptional_variance_zero_comparison_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (fun _ => 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_zero_comparison_inProbability L S r c hr hc hDiff' hRows' hCost'' w a hA m X hX hlaw

theorem exceptional_variance_ae_zero_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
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
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff' hRows' hCost'' w a hA m X hX hlaw hB hβ hEntry

theorem exceptional_variance_mean_empirical_comparison (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) atTop (nhds 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_mean_empirical_comparison L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw

theorem exceptional_variance_empirical_comparison_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (fun _ => 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_comparison_inProbability L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw

theorem exceptional_variance_ae_empirical_comparison (L : EntryLaw) (S : GeneralProfileSequence)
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
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (nhds 0) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_ae_empirical_comparison L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw hB hβ hEntry

theorem exceptional_variance_zero_measure_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ κ : ProbabilityMeasure ℂ, TendstoInMeasure m
      (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (κ : Measure ℂ)) atTop (fun _ => 0)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_zero_measure_inProbability_pressure_criterion L S r c hr hc hDiff' hRows' hCost'' w a hA m X hX hlaw

theorem exceptional_variance_zero_measure_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ κ : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m,
      Tendsto (fun n => zeroProbabilityMeasure (w n) (a n) (X n ω)) atTop (nhds κ)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_zero_measure_almostSure_pressure_criterion L S r c hr hc hDiff' hRows' hCost'' hB hβ hEntry w a hA m X hX hlaw

theorem exceptional_variance_empirical_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ κ : ProbabilityMeasure ℂ, TendstoInMeasure m
      (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (κ : Measure ℂ)) atTop (fun _ => 0)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_inProbability_pressure_criterion L S r c hr hc hDiff' hRows' hCost'' a hA m X hX hlaw

theorem exceptional_variance_empirical_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ κ : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m,
      Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω)) atTop (nhds κ)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) g := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_almostSure_pressure_criterion L S r c hr hc hDiff' hRows' hCost'' hB hβ hEntry a hA m X hX hlaw

theorem exceptional_variance_scalar_permanent_criterion (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_scalar_permanent_criterion S r c hr hc hDiff' hRows' hCost'' 

theorem exceptional_variance_scalar_limit_identifies_radial_law (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    (H : ℝ → ℝ) (hLimit : ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t))) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) ∧
      RotationInvariant (ν : Measure ℂ) ∧ Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      H = radialLogPressure ν ∧
      (∀ q : ℝ, 0 < q → (ν : Measure ℂ).real {w : ℂ | ‖w‖^2 ≤ q} =
        derivWithin H (Set.Ici (Real.log q)) (Real.log q)) ∧
      Tendsto (fun q : ℝ => derivWithin H (Set.Ici (Real.log q)) (Real.log q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ν : Measure ℂ).real {0})) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_scalar_limit_identifies_radial_law S r c hr hc hDiff' hRows' hCost'' H hLimit

end EllipticLaw.Section4
