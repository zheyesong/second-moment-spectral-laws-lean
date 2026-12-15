module
public import EllipticLaw.Section4.ScalarESDPressureCriteria
public import EllipticLaw.Section4.ExceptionalVarianceSequence

/-! # The scalar and circular-law ESD criteria for exceptional variances -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem exceptional_variance_empirical_radial_target_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ProbabilityMeasure ℂ) (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_radial_target_inProbability_criterion L S r c hr hc hDiff' hRows' hCost'' m X hX hlaw ν hRotν hLogν

theorem exceptional_variance_empirical_radial_target_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ProbabilityMeasure ℂ) (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    (∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_radial_target_almostSure_criterion L S r c hr hc hDiff' hRows' hCost'' hB hβ hEntry m X hX hlaw ν hRotν hLogν

theorem exceptional_variance_empirical_circular_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (circularProbabilityMeasure : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (circularScalarPressure t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_circular_inProbability_criterion L S r c hr hc hDiff' hRows' hCost'' m X hX hlaw

theorem exceptional_variance_empirical_circular_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds circularProbabilityMeasure)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (circularScalarPressure t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_circular_almostSure_criterion L S r c hr hc hDiff' hRows' hCost'' hB hβ hEntry m X hX hlaw

theorem exceptional_variance_empirical_scalar_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ ν : ProbabilityMeasure ℂ, TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_scalar_inProbability_criterion L S r c hr hc hDiff' hRows' hCost'' m X hX hlaw

theorem exceptional_variance_empirical_scalar_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => (∑ p ∈ E n, Real.log (1 + S.S n p.1 p.2)) / (n + 1 : ℝ)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ ν : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  have hCost' : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0) := by
    simpa only [exceptionalLogCost_eq_sum_edges, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hCost
  obtain ⟨r, c, hr, hc, hDiff', hRows', hCost''⟩ :=
    exists_exceptional_vanishing_cost_rescaling S E hDiff hRows hCost'
  exact fockBrown_rescaled_empirical_scalar_almostSure_criterion L S r c hr hc hDiff' hRows' hCost'' hB hβ hEntry m X hX hlaw

end EllipticLaw.Section4
