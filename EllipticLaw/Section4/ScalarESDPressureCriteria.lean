module
public import EllipticLaw.Section4.ScalarPressureTargetCriterion

/-! # Corollary 1.4: scalar permanent criteria for ESD convergence and the circular-law target -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem fockBrown_empirical_radial_target_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ProbabilityMeasure ℂ) (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ) ∂m) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_mean_empirical_comparison L S hDiff hRows (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw
  have hIff := random_weak_inProbability_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω))
    (fun n ν => (measurable_boundedLipschitzDist_empirical ν).comp (hX n)) μ ν hComp
  simpa only [empiricalProbabilityMeasure_coe] using hIff.trans
    (fockBrown_weak_target_iff_scalar_pressure S hDiff hRows ν hRotν hLogν)

theorem fockBrown_empirical_circular_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (circularProbabilityMeasure : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (circularScalarPressure t)) := by
  simpa only [circularProbabilityMeasure_radial_pressure] using!
    fockBrown_empirical_radial_target_inProbability_criterion L S hDiff hRows m X hX hlaw circularProbabilityMeasure
      circularProbabilityMeasure_rotationInvariant circularProbabilityMeasure_logMoment

theorem fockBrown_empirical_scalar_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ ν : ProbabilityMeasure ℂ, TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ) ∂m) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_mean_empirical_comparison L S hDiff hRows (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw
  have hExists : (∃ ν : ProbabilityMeasure ℂ, TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔ ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) := by
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (random_weak_inProbability_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω))
    (fun n ν => (measurable_boundedLipschitzDist_empirical ν).comp (hX n)) μ ν hComp).mp hν
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (random_weak_inProbability_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω))
    (fun n ν => (measurable_boundedLipschitzDist_empirical ν).comp (hX n)) μ ν hComp).mpr hν
  exact hExists.trans (fockBrown_scalar_permanent_criterion S hDiff hRows )

theorem fockBrown_empirical_radial_target_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ)) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_ae_empirical_comparison L S hDiff hRows (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw hB hβ hEntry
  have hIff := ae_random_weak_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω)) μ ν hComp
  simpa only [empiricalProbabilityMeasure_coe] using hIff.trans
    (fockBrown_weak_target_iff_scalar_pressure S hDiff hRows ν hRotν hLogν)

theorem fockBrown_empirical_circular_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds circularProbabilityMeasure)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (circularScalarPressure t)) := by
  simpa only [circularProbabilityMeasure_radial_pressure] using!
    fockBrown_empirical_radial_target_almostSure_criterion L S hDiff hRows hB hβ hEntry m X hX hlaw circularProbabilityMeasure
      circularProbabilityMeasure_rotationInvariant circularProbabilityMeasure_logMoment

theorem fockBrown_empirical_scalar_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ ν : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ)) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_ae_empirical_comparison L S hDiff hRows (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw hB hβ hEntry
  have hExists : (∃ ν : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν)) ↔ ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) := by
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (ae_random_weak_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω)) μ ν hComp).mp hν
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (ae_random_weak_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω)) μ ν hComp).mpr hν
  exact hExists.trans (fockBrown_scalar_permanent_criterion S hDiff hRows )

theorem fockBrown_rescaled_empirical_radial_target_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ProbabilityMeasure ℂ) (hRotν : RotationInvariant (ν : Measure ℂ))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν) :
    (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ) ∂m) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_rescaled_mean_empirical_comparison L S r c hr hc hDiff hRows hCost (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw
  have hIff := random_weak_inProbability_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω))
    (fun n ν => (measurable_boundedLipschitzDist_empirical ν).comp (hX n)) μ ν hComp
  simpa only [empiricalProbabilityMeasure_coe] using hIff.trans
    (fockBrown_rescaled_weak_target_iff_scalar_pressure S r c hr hc hDiff hRows hCost ν hRotν hLogν)

theorem fockBrown_rescaled_empirical_circular_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (circularProbabilityMeasure : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (circularScalarPressure t)) := by
  simpa only [circularProbabilityMeasure_radial_pressure] using!
    fockBrown_rescaled_empirical_radial_target_inProbability_criterion L S r c hr hc hDiff hRows hCost m X hX hlaw circularProbabilityMeasure
      circularProbabilityMeasure_rotationInvariant circularProbabilityMeasure_logMoment

theorem fockBrown_rescaled_empirical_scalar_inProbability_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ ν : ProbabilityMeasure ℂ, TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ) ∂m) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_rescaled_mean_empirical_comparison L S r c hr hc hDiff hRows hCost (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw
  have hExists : (∃ ν : ProbabilityMeasure ℂ, TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) ↔ ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) := by
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (random_weak_inProbability_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω))
    (fun n ν => (measurable_boundedLipschitzDist_empirical ν).comp (hX n)) μ ν hComp).mp hν
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (random_weak_inProbability_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω))
    (fun n ν => (measurable_boundedLipschitzDist_empirical ν).comp (hX n)) μ ν hComp).mpr hν
  exact hExists.trans (fockBrown_rescaled_scalar_permanent_criterion S r c hr hc hDiff hRows hCost )

theorem fockBrown_rescaled_empirical_radial_target_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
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
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ)) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_rescaled_ae_empirical_comparison L S r c hr hc hDiff hRows hCost (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw hB hβ hEntry
  have hIff := ae_random_weak_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω)) μ ν hComp
  simpa only [empiricalProbabilityMeasure_coe] using hIff.trans
    (fockBrown_rescaled_weak_target_iff_scalar_pressure S r c hr hc hDiff hRows hCost ν hRotν hLogν)

theorem fockBrown_rescaled_empirical_circular_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds circularProbabilityMeasure)) ↔
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (circularScalarPressure t)) := by
  simpa only [circularProbabilityMeasure_radial_pressure] using!
    fockBrown_rescaled_empirical_radial_target_almostSure_criterion L S r c hr hc hDiff hRows hCost hB hβ hEntry m X hX hlaw circularProbabilityMeasure
      circularProbabilityMeasure_rotationInvariant circularProbabilityMeasure_logMoment

theorem fockBrown_rescaled_empirical_scalar_almostSure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    (∃ ν : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) := by
  let μ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)
  have hComp : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist
      (empiricalProbabilityMeasure (X n ω) : Measure ℂ) (μ n : Measure ℂ)) atTop (nhds 0) := by
    simpa only [Matrix.diagonal_zero, zero_add, empiricalProbabilityMeasure_coe] using!
      fockBrown_rescaled_ae_empirical_comparison L S r c hr hc hDiff hRows hCost (fun _ _ => 0) zero_diagonal_mean_square_bounded m X hX hlaw hB hβ hEntry
  have hExists : (∃ ν : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν)) ↔ ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) := by
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (ae_random_weak_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω)) μ ν hComp).mp hν
    · rintro ⟨ν, hν⟩
      refine ⟨ν, ?_⟩
      exact (ae_random_weak_iff_deterministic_weak m (fun n ω => empiricalProbabilityMeasure (X n ω)) μ ν hComp).mpr hν
  exact hExists.trans (fockBrown_rescaled_scalar_permanent_criterion S r c hr hc hDiff hRows hCost )

end EllipticLaw.Section4
