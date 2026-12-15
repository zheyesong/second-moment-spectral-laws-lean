module

public import EllipticLaw.Section4.FockBrownRandomComparison
public import EllipticLaw.Section4.ZeroMeasurePressureCriterion

/-! # Corollary 4.2: random-zero pressure criteria without a comparison hypothesis -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem fockBrown_zero_measure_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) : Integrable (fun z : ℂ => Real.log (1 + ‖z‖^2)) (ν n) :=
    fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hApprox (T : ℝ) := permanentPressure_fockBrown_tendsto S hDiff
    (row_tails_imply_bounded_log_row_average S hRows) a T
  have hComp := fockBrown_mean_zero_comparison L S hDiff hRows w a hA m X hX hlaw
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact random_pressure_inProbability_criterion m (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ) ν hComp hLog
    (uniformLogarithmicTails_of_row_tails_pressure S hRows a hA (fun n => (ν n : Measure ℂ)) hLog hApprox)
    (fun n => permanentPressure (S.S n) (a n)) hp hApprox


theorem fockBrown_zero_measure_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hLog (n : ℕ) : Integrable (fun z : ℂ => Real.log (1 + ‖z‖^2)) (ν n) :=
    fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n)
  have hApprox (T : ℝ) := permanentPressure_fockBrown_tendsto S hDiff
    (row_tails_imply_bounded_log_row_average S hRows) a T
  have hComp := fockBrown_ae_zero_comparison L S hDiff hRows w a hA m X hX hlaw hB hβ hEntry
  have hp (n : ℕ) : PlanarLocallyIntegrable (permanentPressure (S.S n) (a n)) := by
    intro T
    exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
      (Metric.closedBall_subset_ball (by linarith))
  exact random_pressure_almostSure_criterion m (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω)) ν hComp hLog
    (uniformLogarithmicTails_of_row_tails_pressure S hRows a hA (fun n => (ν n : Measure ℂ)) hLog hApprox)
    (fun n => permanentPressure (S.S n) (a n)) hp hApprox


theorem fockBrown_empirical_inProbability_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  simpa only [determinant_zeroMeasure_eq_empirical] using!
    fockBrown_zero_measure_inProbability_pressure_criterion L S hDiff hRows (fun n => determinantPhases (Fin (n + 1)))
      a hA m X hX hlaw


theorem fockBrown_empirical_almostSure_pressure_criterion (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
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
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical] using!
    fockBrown_zero_measure_almostSure_pressure_criterion L S hDiff hRows hB hβ hEntry
      (fun n => determinantPhases (Fin (n + 1))) a hA m X hX hlaw


end EllipticLaw.Section4
