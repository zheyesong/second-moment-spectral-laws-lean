module
public import EllipticLaw.Section4.FockBrownPressureLimit

/-! # The pressure limit is the actual random zero/ESD limit and its Laplacian identifies the law -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Distributions
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem fockBrown_zero_limit_inProbability_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  obtain ⟨ν, hWeak, hLog, hEq, hLap⟩ := fockBrown_pressure_limit_distributional_laplacian S hDiff hRows a hA g hg hLocal
  have hComp := fockBrown_mean_zero_comparison L S hDiff hRows w a hA m X hX hlaw
  refine ⟨ν, ?_, hLog, hEq, hLap⟩
  exact (random_weak_inProbability_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ)
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν hComp).mpr hWeak

theorem fockBrown_empirical_limit_inProbability_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_zero_limit_inProbability_identified L S hDiff hRows (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw g hg hLocal

theorem fockBrown_zero_limit_almostSure_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (∀ᵐ ω ∂m, Tendsto (fun n => zeroProbabilityMeasure (w n) (a n) (X n ω)) atTop (nhds ν)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  obtain ⟨ν, hWeak, hLog, hEq, hLap⟩ := fockBrown_pressure_limit_distributional_laplacian S hDiff hRows a hA g hg hLocal
  have hComp := fockBrown_ae_zero_comparison L S hDiff hRows w a hA m X hX hlaw hB hβ hEntry
  refine ⟨ν, ?_, hLog, hEq, hLap⟩
  exact (ae_random_weak_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν hComp).mpr hWeak

theorem fockBrown_empirical_limit_almostSure_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω)) atTop (nhds ν)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using!
    fockBrown_zero_limit_almostSure_identified L S hDiff hRows hB hβ hEntry (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw g hg hLocal

theorem fockBrown_rescaled_zero_limit_inProbability_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  obtain ⟨ν, hWeak, hLog, hEq, hLap⟩ := fockBrown_rescaled_pressure_limit_distributional_laplacian S r c hr hc hDiff hRows hCost a hA g hg hLocal
  have hComp := fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw
  refine ⟨ν, ?_, hLog, hEq, hLap⟩
  exact (random_weak_inProbability_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ)
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν hComp).mpr hWeak

theorem fockBrown_rescaled_empirical_limit_inProbability_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (Matrix.diagonal (a n) + X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_rescaled_zero_limit_inProbability_identified L S r c hr hc hDiff hRows hCost (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw g hg hLocal

theorem fockBrown_rescaled_zero_limit_almostSure_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (∀ᵐ ω ∂m, Tendsto (fun n => zeroProbabilityMeasure (w n) (a n) (X n ω)) atTop (nhds ν)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  obtain ⟨ν, hWeak, hLog, hEq, hLap⟩ := fockBrown_rescaled_pressure_limit_distributional_laplacian S r c hr hc hDiff hRows hCost a hA g hg hLocal
  have hComp := fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw hB hβ hEntry
  refine ⟨ν, ?_, hLog, hEq, hLap⟩
  exact (ae_random_weak_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν hComp).mpr hWeak

theorem fockBrown_rescaled_empirical_limit_almostSure_identified (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g)
    (hLocal : TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g) :
    ∃ ν : ProbabilityMeasure ℂ, (∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (Matrix.diagonal (a n) + X n ω)) atTop (nhds ν)) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν ∧
      planarDistributionLaplacian (planeFunctionDistribution g) =
        (2 * Real.pi) • planeMeasureDistribution (ν : Measure ℂ) := by
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using!
    fockBrown_rescaled_zero_limit_almostSure_identified L S r c hr hc hDiff hRows hCost hB hβ hEntry (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw g hg hLocal

end EllipticLaw.Section4
