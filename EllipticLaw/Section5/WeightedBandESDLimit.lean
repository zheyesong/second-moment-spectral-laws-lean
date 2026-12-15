module

public import EllipticLaw.Section5.WeightedBandBrownLimit
public import EllipticLaw.Section5.CommonBrownComparison
public import EllipticLaw.Section5.BoundedDiagonalMeanSquare

/-! # Weighted periodic-band ESD limits under arbitrary dimension couplings -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (L : EntryLaw) (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
  {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
  (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
  (W : ℕ → ℕ) (hW : Tendsto W atTop atTop)
  (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
  {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
  (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  (hX : ∀ n, Measurable (X n))
  (hlaw : ∀ n, Measure.map (X n) m = Measure.map (randomMatrix (weightedPeriodicBandProfile b n (W n)))
    (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hb hB hbB hCont hW hSub hX hlaw

theorem weighted_band_ESD_inProbability :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω))
      (envelopeCircularMixture b : Measure ℂ)) atTop (fun _ => 0) := by
  let S := weightedPeriodicBandSequence b hb W
  have h := phase_zeros_inProbability_of_brown_limit L S
    (weightedPeriodicBandSequence_vanishing b hb hB hbB W hW)
    (bounded_profile_rows_imply_log_tails S (sq_nonneg B)
      (weightedPeriodicBandSequence_row_bound b hb hB hbB W))
    (fun n => determinantPhases (Fin (n + 1))) (fun _ _ => 0)
    zero_diagonal_mean_square_bounded m X hX hlaw (envelopeCircularMixture b)
    (weighted_band_brown_weak_limit b hb hB hbB hCont W hSub)
  simpa only [determinant_zeroMeasure_eq_empirical, Matrix.diagonal_zero, zero_add] using h

theorem weighted_band_ESD_almostSure {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) C β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop
      (nhds (envelopeCircularMixture b)) := by
  let S := weightedPeriodicBandSequence b hb W
  have h := phase_zeros_almostSure_of_brown_limit L S
    (weightedPeriodicBandSequence_vanishing b hb hB hbB W hW)
    (bounded_profile_rows_imply_log_tails S (sq_nonneg B)
      (weightedPeriodicBandSequence_row_bound b hb hB hbB W))
    (fun n => determinantPhases (Fin (n + 1))) (fun _ _ => 0)
    zero_diagonal_mean_square_bounded m X hX hlaw (envelopeCircularMixture b)
    (weighted_band_brown_weak_limit b hb hB hbB hCont W hSub) hC hβ hEntry
  simpa only [determinant_zeroProbabilityMeasure_eq_empirical, Matrix.diagonal_zero, zero_add] using h

theorem weighted_band_ESD_mean :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω))
      (envelopeCircularMixture b : Measure ℂ) ∂m) atTop (nhds 0) := by
  let S := weightedPeriodicBandSequence b hb W
  have h := phase_zeros_mean_limit_of_brown_limit L S
    (weightedPeriodicBandSequence_vanishing b hb hB hbB W hW)
    (bounded_profile_rows_imply_log_tails S (sq_nonneg B)
      (weightedPeriodicBandSequence_row_bound b hb hB hbB W))
    (fun n => determinantPhases (Fin (n + 1))) (fun _ _ => 0)
    zero_diagonal_mean_square_bounded m X hX hlaw (envelopeCircularMixture b)
    (weighted_band_brown_weak_limit b hb hB hbB hCont W hSub)
  simpa only [determinant_zeroMeasure_eq_empirical, Matrix.diagonal_zero, zero_add] using h

end EllipticLaw.Section5
