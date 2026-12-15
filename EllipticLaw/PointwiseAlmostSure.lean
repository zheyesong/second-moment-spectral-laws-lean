module

public import EllipticLaw.RemainingInputs
public import EllipticLaw.Appendix.AlmostSureDeterminantConcentration

/-! # Pointwise almost-sure potentials from expected convergence and concentration -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem abs_mean_sub_const_le_expected_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (u : ℝ) :
    |(∫ x, f x ∂μ) - u| ≤ ∫ x, |f x - u| ∂μ := by
  have hh := norm_integral_le_integral_norm (fun x => f x - u) (μ := μ)
  rw [integral_sub hf (integrable_const u)] at hh
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using! hh

theorem ae_pointwise_potential_convergence_from_expected (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1)))
    (z : ℂ) (hz : z ≠ 0) (U : ℝ)
    (hExpected : Tendsto (fun n => ∫ x, |normalizedLogDet (reciprocalMatrix P D (S n) x) z - U|
      ∂sampleMeasure P D (n + 1)) atTop (nhds 0)) :
    ∀ᵐ w ∂μ, Tendsto (fun n => normalizedLogDet (X n w) z) atTop (nhds U) := by
  let m := fun n => ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1)
  have hi (n : ℕ) : Integrable (fun x => normalizedLogDet (reciprocalMatrix P D (S n) x) z)
      (sampleMeasure P D (n + 1)) := by
    simpa only [normalizedLogDet, Fintype.card_fin] using!
      (determinant_log_integrability_off_zero P D (S n) (hsym n) hz).2.div_const (n + 1 : ℕ)
  have hmean : Tendsto m atTop (nhds U) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hExpected).2 ε hε] with n hn
    have hh := (abs_mean_sub_const_le_expected_error (sampleMeasure P D (n + 1)) (hi n) U).trans_lt hn
    simpa only [Real.dist_eq] using! hh
  have hfluct := ae_determinant_fluctuation_zero_of_star_smallBall P D A hA hSB S hsym μ X hX hlaw z
  filter_upwards [hfluct] with w hw
  have hh := hw.add hmean
  simpa only [m, sub_add_cancel, zero_add] using! hh

end EllipticLaw
