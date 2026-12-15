module

public import EllipticLaw.Appendix.StarLogResampling

/-! # One-star resampling with an explicitly supplied moment constant -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem star_log_resampling_from_paper_secondMoment (P : PairLaw) (D : DiagonalLaw)
    {ι : Type} [Fintype ι] [LinearOrder ι] (c : StarFeatureIndex ι P.dim D.dim → ℂ) (hc : c≠0)
    {A K : ℝ} (hA : 0 ≤ A)
    (hSB : HasPowerSmallBall (starMeasure P D ι)
      (fun x => starPolynomialEval P D c x/(starPaperM P D c:ℂ)) A (1/48))
    (hMoment : (∫ x, ‖starPolynomialEval P D c x‖^2 ∂starMeasure P D ι) ≤
      K*(starPaperM P D c)^2) :
    Integrable (fun p => Real.exp ((1/192:ℝ)*
      |Real.log ‖starPolynomialEval P D c p.1‖-Real.log ‖starPolynomialEval P D c p.2‖|))
        ((starMeasure P D ι).prod (starMeasure P D ι)) ∧
      (∫ p, Real.exp ((1/192:ℝ)*
        |Real.log ‖starPolynomialEval P D c p.1‖-Real.log ‖starPolynomialEval P D c p.2‖|)
          ∂(starMeasure P D ι).prod (starMeasure P D ι)) ≤ 2+K+A := by
  let μ := starMeasure P D ι
  let f := starPolynomialEval P D c
  let m := starPaperM P D c
  have hm : 0 < m := starPaperM_pos P D c hc
  have hf : Measurable f := (starPolynomialEval_continuous P D c).measurable
  have hLp : MemLp f 2 μ := starPolynomial_memLp P D c
  have hfst : MeasurePreserving (Prod.fst : StarCoordinates P D ι × StarCoordinates P D ι → _)
      (μ.prod μ) μ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : StarCoordinates P D ι × StarCoordinates P D ι → _)
      (μ.prod μ) μ := measurePreserving_snd
  have hsf := hSB.comp_measurePreserving (hf.div_const (m:ℂ)) hfst
  have hsg := hSB.comp_measurePreserving (hf.div_const (m:ℂ)) hsnd
  have hnorm : Measurable (fun x => ‖f x‖^2) := hf.norm.pow_const 2
  have hleft : (∫ p, ‖f p.1‖^2 ∂μ.prod μ) ≤ K*m^2 := by
    rw [integral_comp_measurePreserving hfst hnorm.aestronglyMeasurable]
    exact hMoment
  have hright : (∫ p, ‖f p.2‖^2 ∂μ.prod μ) ≤ K*m^2 := by
    rw [integral_comp_measurePreserving hsnd hnorm.aestronglyMeasurable]
    exact hMoment
  have hh := normalized_log_resampling_exponentialMoment_bound (μ.prod μ)
    (hf.comp measurable_fst) (hf.comp measurable_snd)
    (hLp.comp_measurePreserving hfst) (hLp.comp_measurePreserving hsnd)
    hA (by norm_num : (0:ℝ) < 1/192) (by norm_num : (2:ℝ)*(1/192) < 1/48)
    (by norm_num : (1/192:ℝ) ≤ 1) hm hsf hsg hleft hright
  have hexp : -(1/48:ℝ)/(2*(1/192))= -2 := by norm_num
  rw [hexp,integral_shifted_inverse_square,mul_one] at hh
  exact hh

end EllipticLaw
