module

public import EllipticLaw.Appendix.SupportLawComplexSmallBall
public import EllipticLaw.Appendix.SupportLawComplexSecondMoment

/-! # Appendix A.3: the full uniform star small-ball estimates are proved

The constant is chosen from the support maps, common covariance and supplied
density and mixed-moment bounds before choosing a target law, star size, or
coefficients. The laws need not have the same entire real covariance.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem supportLaw_star_full_smallBall_uniform (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ), c ≠ 0 → ∀ L : StarSupportLaw P D,
      HasStarLawEnvelope L B0 M →
      HasPowerSmallBall (L.starMeasure ι)
        (fun ω => starPolynomialEval P D c ω/(starPaperM P D c:ℂ)) A (1/48) := by
  obtain ⟨C,hC,hShift⟩ := supportLaw_star_shift_smallBall_uniform P D B0 hM
  obtain ⟨V,hV,hVar⟩ := supportLaw_star_variance_upper_uniform P D B0 hM
  refine ⟨C+4*V+4,by linarith,?_⟩
  intro ι _ _ c hc L hL
  haveI : IsProbabilityMeasure (L.starMeasure ι) := by
    unfold StarSupportLaw.starMeasure
    infer_instance
  have hscale : starPaperM P D c^2 = ‖c .constant‖^2+starPaperB P D c^2 := by
    rw [starPaperM_sq,starPaperMSq_eq_constant_add_BSq,starPaperB_sq]
  obtain ⟨hi,hv⟩ := hVar c L hL
  have hv' : (∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(L.starMeasure ι)) ≤
      V*starPaperB P D c^2 := by rwa [starPaperB_sq]
  have hh := smallBall_nonconstant_to_full_scale (L.starMeasure ι) (starPolynomialEval P D c)
    (c .constant) (Real.sqrt_nonneg _) (starPaperM_pos P D c hc) (by linarith : 0 ≤ C) hV.le
    (by norm_num : (0:ℝ) < 1/24) (by norm_num : (1/24:ℝ) ≤ 2) hscale hi hv'
    (fun hB w => hShift c L hL hB w)
  norm_num only [show ((1/24:ℝ)/2) = 1/48 by norm_num] at hh
  exact hh

end EllipticLaw
