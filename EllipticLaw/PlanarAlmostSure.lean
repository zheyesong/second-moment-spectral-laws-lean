module

public import EllipticLaw.PointwiseAlmostSure
public import EllipticLaw.Appendix.LocalDeterminantConcentration
public import EllipticLaw.Appendix.EllipticMeasureNormalization

/-! # Almost-sure potential convergence at planar almost every point

The expected-potential conclusion remains an explicit hypothesis. Fubini moves
its pointwise almost-sure consequence to one event of probability one.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realAxis_volume_zero : volume {z : ℂ | z.im = 0} = 0 := by
  have hs : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod (measurableSet_singleton 0)
  have hh := Measure.map_apply Complex.volume_preserving_equiv_real_prod.measurable hs
    (μ := (volume : Measure ℂ))
  rw [Complex.volume_preserving_equiv_real_prod.map_eq] at hh
  have hpre : Complex.measurableEquivRealProd ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) =
      {z : ℂ | z.im = 0} := by
    ext z
    simp
  rw [hpre] at hh
  rw [← hh]
  change ((volume : Measure ℝ).prod volume) ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0
  simp

theorem focalSegment_volume_zero (ρ : ℝ) : volume (focalSegment ρ) = 0 :=
  measure_mono_null (fun _ hz => hz.1) realAxis_volume_zero

theorem ae_planar_potential_convergence_from_expected (P : PairLaw) (D : DiagonalLaw)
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
    ∀ᵐ w ∂μ, ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => normalizedLogDet (X n w) z) atTop
        (nhds (horizontalEllipticPotential P.rho z)) := by
  have hzAE : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ focalSegment P.rho := by
    simpa only [ae_iff, not_not] using! focalSegment_volume_zero P.rho
  have hpoint : ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ w ∂μ,
      Tendsto (fun n => normalizedLogDet (X n w) z) atTop
        (nhds (horizontalEllipticPotential P.rho z)) := by
    filter_upwards [hzAE] with z hz
    exact ae_pointwise_potential_convergence_from_expected P D A hA hSB S.S
      (fun n => (S.stochastic n).symmetric) μ X hX hlaw z
      (ne_zero_of_not_mem_focalSegment P.rho hz) _ (hExpected hτ z hz)
  have hU : Measurable (horizontalEllipticPotential P.rho) :=
    horizontalEllipticPotential_measurable (norm_nonneg P.tau) P.tau_lt_one
  have hm : MeasurableSet {p : Ω × ℂ |
      Tendsto (fun n => normalizedLogDet (X n p.1) p.2) atTop
        (nhds (horizontalEllipticPotential P.rho p.2))} := by
    exact measurableSet_tendsto_fun
      (fun n => normalizedLogDet_random_joint_measurable (hX n)) (hU.comp measurable_snd)
  exact (Measure.ae_ae_comm hm).mpr hpoint

end EllipticLaw
