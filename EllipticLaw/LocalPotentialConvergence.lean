module

public import EllipticLaw.Appendix.ExpectedPotentialLocalL2
public import EllipticLaw.PlanarAlmostSure
public import EllipticLaw.Appendix.PlanarSpectralPotential

/-! # Almost-sure local L1 potentials from expected convergence and concentration

The local uniform-integrability step is proved from the actual second-moment
Frobenius identity and the deterministic negative-potential estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem canonical_mean_tendsto_from_expected (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hτ : P.tau = (P.rho : ℂ)) (hExpected : Obligations.PointwiseExpectedPotential P D S)
    (z : ℂ) (hz : z ∉ focalSegment P.rho) :
    Tendsto (fun n => ∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z
      ∂sampleMeasure P D (n + 1)) atTop (nhds (horizontalEllipticPotential P.rho z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp (hExpected hτ z hz)).2 ε hε] with n hn
  have hi : Integrable (fun x => normalizedLogDet (reciprocalMatrix P D (S.S n) x) z)
      (sampleMeasure P D (n + 1)) := by
    simpa only [normalizedLogDet, Fintype.card_fin] using!
      (determinant_log_integrability_off_zero P D (S.S n) (S.stochastic n).symmetric
        (ne_zero_of_not_mem_focalSegment P.rho hz)).2.div_const (n + 1 : ℕ)
  have hh := (abs_mean_sub_const_le_expected_error (sampleMeasure P D (n + 1)) hi _).trans_lt hn
  simpa only [Real.dist_eq] using! hh

theorem canonical_mean_ae_tendsto_from_expected (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hτ : P.tau = (P.rho : ℂ)) (hExpected : Obligations.PointwiseExpectedPotential P D S) :
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => ∫ x,
      normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1))
        atTop (nhds (horizontalEllipticPotential P.rho z)) := by
  have hzAE : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ focalSegment P.rho := by
    simpa only [ae_iff, not_not] using! focalSegment_volume_zero P.rho
  filter_upwards [hzAE] with z hz
  exact canonical_mean_tendsto_from_expected P D S hτ hExpected z hz

theorem canonical_target_local_integrable_from_expected (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ))
    (hExpected : Obligations.PointwiseExpectedPotential P D S)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (horizontalEllipticPotential P.rho) s := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hh := memLp_two_limit_of_integral_square_bound (volume.restrict s)
    (fun n z => ∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1))
    (horizontalEllipticPotential P.rho)
    (fun n => (normalizedLogDet_canonical_mean_measurable P D (S.S n)).aestronglyMeasurable)
    (horizontalEllipticPotential_measurable (norm_nonneg P.tau) P.tau_lt_one).aestronglyMeasurable
    (2 * Real.pi + 2 * (∫ z in s, ‖z‖ ^ 2) + 2 * volume.real s)
    (fun n => (reciprocalMatrix_expected_potential_local_square_bound P D (by omega)
      (S.S n) (S.stochastic n) s hs hz2).1)
    (fun n => (reciprocalMatrix_expected_potential_local_square_bound P D (by omega)
      (S.S n) (S.stochastic n) s hs hz2).2)
    (ae_restrict_of_ae (canonical_mean_ae_tendsto_from_expected P D S hτ hExpected))
  exact hh.integrable (by norm_num)

theorem canonical_mean_local_L1_from_expected (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hτ : P.tau = (P.rho : ℂ)) (hExpected : Obligations.PointwiseExpectedPotential P D S)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Tendsto (fun n => ∫ z in s,
      |(∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1)) -
        horizontalEllipticPotential P.rho z|) atTop (nhds 0) := by
  apply reciprocalMatrix_mean_local_L1_tendsto P D S s hs hz2 _
    (horizontalEllipticPotential_measurable (norm_nonneg P.tau) P.tau_lt_one)
  have hzAE : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ focalSegment P.rho := by
    simpa only [ae_iff, not_not] using! focalSegment_volume_zero P.rho
  filter_upwards [ae_restrict_of_ae hzAE] with z hz
  exact canonical_mean_tendsto_from_expected P D S hτ hExpected z hz

theorem ae_local_L1_potential_convergence_from_expected (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ))
    (hExpected : Obligations.PointwiseExpectedPotential P D S)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n + 1)))
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ z in s,
      |normalizedLogDet (X n ω) z - horizontalEllipticPotential P.rho z|) atTop (nhds 0) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hfluct := ae_local_L1_determinant_concentration_of_star_smallBall P D A hA hSB S.S
    (fun n => (S.stochastic n).symmetric) μ X hX hlaw (volume.restrict s)
  have hmean := canonical_mean_local_L1_from_expected P D S hτ hExpected s hs hz2
  have hUi := canonical_target_local_integrable_from_expected P D S hτ hExpected s hs hz2
  have hmi (n : ℕ) : IntegrableOn (fun z => ∫ x,
      normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1)) s := by
    have hm := (normalizedLogDet_canonical_mean_measurable P D (S.S n)).aestronglyMeasurable
      (μ := volume.restrict s)
    have h2 := (reciprocalMatrix_expected_potential_local_square_bound P D (by omega)
      (S.S n) (S.stochastic n) s hs hz2).1
    exact ((memLp_two_iff_integrable_sq hm).mpr h2).integrable (by norm_num)
  filter_upwards [hfluct] with ω hω
  have hupper := hω.add hmean
  apply squeeze_zero (fun n => integral_nonneg (fun z => abs_nonneg _)) _ (by simpa using! hupper)
  intro n
  have hXi := normalizedLogDet_local_integrable (X n ω) s hs hz2
  calc
    _ ≤ ∫ z in s, |normalizedLogDet (X n ω) z -
        (∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1))| +
        |(∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1)) -
          horizontalEllipticPotential P.rho z| := by
      exact integral_mono (hXi.sub hUi).abs (((hXi.sub (hmi n)).abs).add (((hmi n).sub hUi).abs))
        (fun z => abs_sub_le _ _ _)
    _ = _ := integral_add (hXi.sub (hmi n)).abs ((hmi n).sub hUi).abs

theorem ae_integer_disk_L1_potential_from_expected (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ))
    (hExpected : Obligations.PointwiseExpectedPotential P D S)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n + 1))) :
    ∀ᵐ ω ∂μ, ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |normalizedLogDet (X n ω) z - horizontalEllipticPotential P.rho z|) atTop (nhds 0) := by
  apply ae_all_iff.mpr
  intro r
  apply ae_local_L1_potential_convergence_from_expected P D S hτ hExpected A hA hSB μ X hX hlaw
    (Metric.closedBall (0 : ℂ) (r : ℝ)) (isCompact_closedBall _ _).measure_lt_top.ne
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)

theorem ae_integer_disk_L1_empirical_potential_from_expected (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ))
    (hExpected : Obligations.PointwiseExpectedPotential P D S)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n + 1))) :
    ∀ᵐ ω ∂μ, ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |(∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure (X n ω)) - horizontalEllipticPotential P.rho z|)
        atTop (nhds 0) := by
  filter_upwards [ae_integer_disk_L1_potential_from_expected P D S hτ hExpected A hA hSB μ X hX hlaw] with ω hω
  intro r
  apply (hω r).congr'
  apply Filter.Eventually.of_forall
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_normalizedLogDet_eq_empirical_potential (X n ω))] with z hz
  rw [hz]

end EllipticLaw
