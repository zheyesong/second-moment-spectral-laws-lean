module

public import EllipticLaw.Section5.WeakRadialNecessity
public import EllipticLaw.Section5.CommonBrownComparison

/-! # Theorem 5.3 necessity for random ESD subsequential limits in probability -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem bounded_profile_rows_imply_log_tails (S : GeneralProfileSequence) {M : ℝ}
    (hM : 0 ≤ M) (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) : HasLogarithmicRowTails S := by
  apply bounded_average_variance_implies_row_tails S hM
  intro n
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hRows n i)
  simpa only [rowVarianceSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using hh

theorem theorem53_ESD_subsequential_necessity (L : EntryLaw) (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) {M : ℝ} (hM : 0 < M)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (ν : ProbabilityMeasure ℂ)
    (hLimit : TendstoInMeasure m (fun n ω =>
      boundedLipschitzDist (empiricalEigenvalueMeasure (X (k n) ω)) (ν : Measure ℂ)) atTop (fun _ => 0)) :
    RotationInvariant (ν : Measure ℂ) ∧
      (∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M) ∧
      AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Set.Ioi 0) := by
  have hTails := bounded_profile_rows_imply_log_tails S hM.le hRows
  let μ := fun n ω => zeroProbabilityMeasure (determinantPhases (Fin (k n + 1)))
    (fun _ => 0) (X (k n) ω)
  let κ := fun n => fockBrownMeasure (S.S (k n)) (S.nonneg (k n)) (fun _ => 0)
  have hComp := (fockBrown_mean_zero_comparison L S hDiff hTails
    (fun n => determinantPhases (Fin (n + 1))) (fun _ _ => 0)
    zero_diagonal_mean_square_bounded m X hX hlaw).comp hk
  have hComp' : Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ)
      (κ n : Measure ℂ) ∂m) atTop (nhds 0) := hComp
  have hLimit' : TendstoInMeasure m (fun n ω => boundedLipschitzDist (μ n ω : Measure ℂ)
      (ν : Measure ℂ)) atTop (fun _ => 0) := by
    simpa only [μ, zeroProbabilityMeasure_coe, determinant_zeroMeasure_eq_empirical,
      Matrix.diagonal_zero, zero_add] using hLimit
  have hWeak := (random_weak_inProbability_iff_deterministic_weak m μ
    (fun n τ => random_zero_probability_distance_measurable _ (fun _ => 0) (hX (k n)) τ)
    κ ν hComp').mp hLimit'
  exact theorem53_brown_subsequential_necessity S hM hRows k ν hWeak

end EllipticLaw.Section5
