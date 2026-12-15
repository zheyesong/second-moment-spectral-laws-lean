module

public import EllipticLaw.Section5.ZeroMeasurePairDistance
public import EllipticLaw.Section4.ZeroMeasurePressureCriterion
public import EllipticLaw.Section4.FockBrownRescaledRandomComparison

/-! # Proposition 5.5 under vanishing-cost rescaling: the common Brown approximation for permanental and determinant zeros

The results hold for any two deterministic choices of permutation phases.  In
particular one choice may be the permanent and the other the determinant.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (L : EntryLaw) (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hRows : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (w v : (n : ℕ) → PermutationPhases (Fin (n + 1)))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))

include hr hc hDiff hRows hCost hA hX hlaw

theorem rescaled_mean_phase_pair_distance_tendsto_zero :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (zeroMeasure (v n) (a n) (X n ω)) ∂m) atTop (nhds 0) := by
  have hw := fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw
  have hv := fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost v a hA m X hX hlaw
  apply squeeze_zero (fun n => integral_nonneg (fun _ => boundedLipschitzDist_nonneg _ _))
    (fun n => ?_) (by simpa only [add_zero] using! hw.add hv)
  let ν := fockBrownMeasure (S.S n) (S.nonneg n) (a n)
  have hiw := random_boundedLipschitzDist_zeroMeasure_integrable m (w n)
    (a := fun _ => a n) measurable_const (hX n) ν
  have hiv := random_boundedLipschitzDist_zeroMeasure_integrable m (v n)
    (a := fun _ => a n) measurable_const (hX n) ν
  have hh := integral_mono (random_zeroMeasure_pair_distance_integrable m (w n) (v n) (a n) (hX n))
    (hiw.add hiv) (fun ω => by
      change boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
        (zeroMeasure (v n) (a n) (X n ω)) ≤
        boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν : Measure ℂ) +
        boundedLipschitzDist (zeroMeasure (v n) (a n) (X n ω)) (ν : Measure ℂ)
      simpa only [boundedLipschitzDist_comm (ν : Measure ℂ)] using
        boundedLipschitzDist_triangle (zeroMeasure (w n) (a n) (X n ω)) (ν : Measure ℂ)
          (zeroMeasure (v n) (a n) (X n ω)))
  exact hh.trans_eq (integral_add hiw hiv)

theorem rescaled_common_brown_mean_comparison :
    Tendsto (fun n =>
      (∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
        (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ∂m) +
      ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
        (zeroMeasure (v n) (a n) (X n ω)) ∂m) atTop (nhds 0) := by
  simpa only [add_zero] using!
    (fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw).add
      (rescaled_mean_phase_pair_distance_tendsto_zero L S r c hr hc hDiff hRows hCost w v a hA m X hX hlaw)

theorem rescaled_ae_phase_pair_distance_tendsto_zero
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist
      (zeroMeasure (w n) (a n) (X n ω)) (zeroMeasure (v n) (a n) (X n ω))) atTop (nhds 0) := by
  filter_upwards [fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw hB hβ hEntry,
    fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost v a hA m X hX hlaw hB hβ hEntry] with ω hw hv
  apply squeeze_zero (fun _ => boundedLipschitzDist_nonneg _ _)
    (fun n => ?_) (by simpa only [add_zero] using! hw.add hv)
  simpa only [boundedLipschitzDist_comm
    (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ)] using
    boundedLipschitzDist_triangle (zeroMeasure (w n) (a n) (X n ω))
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ)
      (zeroMeasure (v n) (a n) (X n ω))

theorem rescaled_common_brown_ae_comparison
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m,
      Tendsto (fun n => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
        (fockBrownMeasure (S.S n) (S.nonneg n) (a n))) atTop (nhds 0) ∧
      Tendsto (fun n => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
        (zeroMeasure (v n) (a n) (X n ω))) atTop (nhds 0) :=
  (fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw hB hβ hEntry).and
    (rescaled_ae_phase_pair_distance_tendsto_zero L S r c hr hc hDiff hRows hCost w v a hA m X hX hlaw hB hβ hEntry)

theorem rescaled_phase_zeros_mean_limit_of_brown_limit (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν)) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (ν : Measure ℂ) ∂m) atTop (nhds 0) := by
  exact (mean_random_distance_zero_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ)
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν
    (fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw)).mpr hν

theorem rescaled_phase_zeros_inProbability_of_brown_limit (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν)) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω))
      (ν : Measure ℂ)) atTop (fun _ => 0) := by
  exact (random_weak_inProbability_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n κ => random_zero_probability_distance_measurable (w n) (a n) (hX n) κ)
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν
    (fockBrown_rescaled_mean_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw)).mpr hν

theorem rescaled_phase_zeros_almostSure_of_brown_limit (ν : ProbabilityMeasure ℂ)
    (hν : Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ z : ℂ, HasPowerSmallBall L.law (fun x => x - z) B β) :
    ∀ᵐ ω ∂m, Tendsto (fun n => zeroProbabilityMeasure (w n) (a n) (X n ω)) atTop (nhds ν) :=
  (ae_random_weak_iff_deterministic_weak m
    (fun n ω => zeroProbabilityMeasure (w n) (a n) (X n ω))
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) ν
    (fockBrown_rescaled_ae_zero_comparison L S r c hr hc hDiff hRows hCost w a hA m X hX hlaw hB hβ hEntry)).mpr hν

end EllipticLaw.Section5
