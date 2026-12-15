module
public import EllipticLaw.Section4.MovingRandomProbabilityTests
public import EllipticLaw.Section4.ZeroProbabilityMeasureCoe
public import EllipticLaw.Section4.ExceptionalVarianceConsequences

/-! # Bounded continuous tests in the Brown comparison, including simultaneous almost-sure convergence -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem fockBrown_bounded_test_zero_mean (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  let μ : ℕ → Ω → ProbabilityMeasure ℂ := fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hTail := fockBrownMeasures_uniform_log_tails S hDiff hRows a hA
  have hK := isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail
  have hComp := fockBrown_mean_zero_comparison L S hDiff hRows w a hA m X hX hlaw
  have hTest (n : ℕ) : Measurable (fun ω => ∫ z, f z ∂μ n ω) := by
    have hp : Measurable (fun ω : Ω => (a n, X n ω)) := measurable_const.prodMk (hX n)
    change Measurable (fun ω => ∫ z, f z ∂(zeroProbabilityMeasure (w n) (a n) (X n ω) : Measure ℂ))
    simp only [zeroProbabilityMeasure_coe]
    have hh := (measurable_integral_zeroMeasure (w n) f).comp hp
    change Measurable (fun ω => ∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) at hh
    exact hh
  exact mean_bounded_test_tendsto_of_mean_boundedLipschitz m μ ν hK
    (fun n => random_zero_probability_distance_measurable (w n) (a n) (hX n) (ν n)) hComp f hTest

theorem fockBrown_bounded_test_empirical_mean (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_bounded_test_zero_mean L S hDiff hRows (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw f

theorem fockBrown_bounded_test_zero_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  let μ : ℕ → Ω → ProbabilityMeasure ℂ := fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hTail := fockBrownMeasures_uniform_log_tails S hDiff hRows a hA
  have hK := isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail
  have hComp := fockBrown_mean_zero_comparison L S hDiff hRows w a hA m X hX hlaw
  have hTest (n : ℕ) : Measurable (fun ω => ∫ z, f z ∂μ n ω) := by
    have hp : Measurable (fun ω : Ω => (a n, X n ω)) := measurable_const.prodMk (hX n)
    change Measurable (fun ω => ∫ z, f z ∂(zeroProbabilityMeasure (w n) (a n) (X n ω) : Measure ℂ))
    simp only [zeroProbabilityMeasure_coe]
    have hh := (measurable_integral_zeroMeasure (w n) f).comp hp
    change Measurable (fun ω => ∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) at hh
    exact hh
  exact bounded_test_inProbability_of_mean_boundedLipschitz m μ ν hK
    (fun n => random_zero_probability_distance_measurable (w n) (a n) (hX n) (ν n)) hComp f hTest

theorem fockBrown_bounded_test_empirical_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_bounded_test_zero_inProbability L S hDiff hRows (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw f

theorem fockBrown_bounded_test_zero_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds 0) := by
  let μ : ℕ → Ω → ProbabilityMeasure ℂ := fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hTail := fockBrownMeasures_uniform_log_tails S hDiff hRows a hA
  have hK := isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail
  have hComp := fockBrown_ae_zero_comparison L S hDiff hRows w a hA m X hX hlaw hB hβ hEntry
  exact ae_all_bounded_tests_of_ae_boundedLipschitz m μ ν hK hComp

theorem fockBrown_bounded_test_empirical_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_bounded_test_zero_almostSure L S hDiff hRows (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw hB hβ hEntry

theorem fockBrown_rescaled_bounded_test_zero_mean (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  let μ : ℕ → Ω → ProbabilityMeasure ℂ := fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hApprox := rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost a
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA
    (fun n => (ν n : Measure ℂ)) hLog hApprox
  have hK := isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail
  have hComp := fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw
  have hTest (n : ℕ) : Measurable (fun ω => ∫ z, f z ∂μ n ω) := by
    have hp : Measurable (fun ω : Ω => (a n, X n ω)) := measurable_const.prodMk (hX n)
    change Measurable (fun ω => ∫ z, f z ∂(zeroProbabilityMeasure (w n) (a n) (X n ω) : Measure ℂ))
    simp only [zeroProbabilityMeasure_coe]
    have hh := (measurable_integral_zeroMeasure (w n) f).comp hp
    change Measurable (fun ω => ∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) at hh
    exact hh
  exact mean_bounded_test_tendsto_of_mean_boundedLipschitz m μ ν hK
    (fun n => random_zero_probability_distance_measurable (w n) (a n) (hX n) (ν n)) hComp f hTest

theorem fockBrown_rescaled_bounded_test_empirical_mean (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)| ∂m) atTop (nhds 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_rescaled_bounded_test_zero_mean L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw f

theorem fockBrown_rescaled_bounded_test_zero_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  let μ : ℕ → Ω → ProbabilityMeasure ℂ := fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hApprox := rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost a
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA
    (fun n => (ν n : Measure ℂ)) hLog hApprox
  have hK := isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail
  have hComp := fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw
  have hTest (n : ℕ) : Measurable (fun ω => ∫ z, f z ∂μ n ω) := by
    have hp : Measurable (fun ω : Ω => (a n, X n ω)) := measurable_const.prodMk (hX n)
    change Measurable (fun ω => ∫ z, f z ∂(zeroProbabilityMeasure (w n) (a n) (X n ω) : Measure ℂ))
    simp only [zeroProbabilityMeasure_coe]
    have hh := (measurable_integral_zeroMeasure (w n) f).comp hp
    change Measurable (fun ω => ∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) at hh
    exact hh
  exact bounded_test_inProbability_of_mean_boundedLipschitz m μ ν hK
    (fun n => random_zero_probability_distance_measurable (w n) (a n) (hX n) (ν n)) hComp f hTest

theorem fockBrown_rescaled_bounded_test_empirical_inProbability (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (f : BoundedContinuousFunction ℂ ℝ) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (fun _ => 0) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_rescaled_bounded_test_zero_inProbability L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw f

theorem fockBrown_rescaled_bounded_test_zero_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂zeroMeasure (w n) (a n) (X n ω)) - ∫ z, f z ∂fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds 0) := by
  let μ : ℕ → Ω → ProbabilityMeasure ℂ := fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) := fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hApprox := rescaled_permanentPressure_fockBrown_tendsto S r c hr hc hDiff hRows hCost a
  have hTail := uniformLogarithmicTails_of_rescaled_row_tails_pressure S r c hr hc hRows hCost a hA
    (fun n => (ν n : Measure ℂ)) hLog hApprox
  have hK := isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail
  have hComp := fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw hB hβ hEntry
  exact ae_all_bounded_tests_of_ae_boundedLipschitz m μ ν hK hComp

theorem fockBrown_rescaled_bounded_test_empirical_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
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
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_rescaled_bounded_test_zero_almostSure L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw hB hβ hEntry

end EllipticLaw.Section4
