module

public import EllipticLaw.Appendix.LogResamplingMoments
public import EllipticLaw.Appendix.StarLogTransport
public import EllipticLaw.Appendix.ShiftedInversePowerIntegral

/-! # Appendix A.4: the actual one-star logarithmic resampling hypothesis -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem star_log_resampling_of_smallBall (P : PairLaw) (D : DiagonalLaw) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ), c ≠ 0 →
      ∀ A : ℝ, 0 ≤ A →
      HasPowerSmallBall (starMeasure P D ι)
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48) →
      Integrable (fun p => Real.exp ((1 / 192 : ℝ) *
        |Real.log ‖starPolynomialEval P D c p.1‖ - Real.log ‖starPolynomialEval P D c p.2‖|))
          ((starMeasure P D ι).prod (starMeasure P D ι)) ∧
      (∫ p, Real.exp ((1 / 192 : ℝ) *
        |Real.log ‖starPolynomialEval P D c p.1‖ - Real.log ‖starPolynomialEval P D c p.2‖|)
          ∂(starMeasure P D ι).prod (starMeasure P D ι)) ≤ K + A := by
  obtain ⟨K, hK, hb⟩ := starPolynomial_paper_secondMoment_bounds P D
  refine ⟨2 + K, by linarith, ?_⟩
  intro ι _ _ c hc A hA hSB
  let μ := starMeasure P D ι
  let f := starPolynomialEval P D c
  let M := starPaperM P D c
  have hM : 0 < M := starPaperM_pos P D c hc
  have hm : Measurable f := (starPolynomialEval_continuous P D c).measurable
  have hLp : MemLp f 2 μ := starPolynomial_memLp P D c
  have hfst : MeasurePreserving (Prod.fst : StarCoordinates P D ι × StarCoordinates P D ι → _)
      (μ.prod μ) μ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : StarCoordinates P D ι × StarCoordinates P D ι → _)
      (μ.prod μ) μ := measurePreserving_snd
  have hsf := hSB.comp_measurePreserving (hm.div_const (M : ℂ)) hfst
  have hsg := hSB.comp_measurePreserving (hm.div_const (M : ℂ)) hsnd
  have hnormm : Measurable (fun x => ‖f x‖ ^ 2) := hm.norm.pow_const 2
  have hleft : (∫ p, ‖f p.1‖ ^ 2 ∂μ.prod μ) ≤ K * M ^ 2 := by
    rw [integral_comp_measurePreserving hfst hnormm.aestronglyMeasurable]
    rw [show M ^ 2 = starPaperMSq P D c from starPaperM_sq P D c]
    exact (hb ι c).2
  have hright : (∫ p, ‖f p.2‖ ^ 2 ∂μ.prod μ) ≤ K * M ^ 2 := by
    rw [integral_comp_measurePreserving hsnd hnormm.aestronglyMeasurable]
    rw [show M ^ 2 = starPaperMSq P D c from starPaperM_sq P D c]
    exact (hb ι c).2
  have hh := normalized_log_resampling_exponentialMoment_bound (μ.prod μ)
    (hm.comp measurable_fst) (hm.comp measurable_snd)
    (hLp.comp_measurePreserving hfst) (hLp.comp_measurePreserving hsnd)
    hA (by norm_num : (0 : ℝ) < 1 / 192) (by norm_num : (2 : ℝ) * (1 / 192) < 1 / 48)
    (by norm_num : (1 / 192 : ℝ) ≤ 1) hM hsf hsg hleft hright
  have hexp : -(1 / 48 : ℝ) / (2 * (1 / 192)) = -2 := by norm_num
  rw [hexp, integral_shifted_inverse_square, mul_one] at hh
  exact hh

end EllipticLaw
