module

public import EllipticLaw.Appendix.ReferenceSupportLaw
public import EllipticLaw.Appendix.SupportLawFullSecondMoment
public import EllipticLaw.Appendix.StarResamplingFromMoments
public import EllipticLaw.Appendix.OwnedStarSampling

/-! # A common owned-star resampling constant for every law in the envelope -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_envelope_ownedStar_log_resampling (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : StarSupportLaw P D) (hL : HasStarLawEnvelope L B M)
      (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1),
      let P0 := L.toPairLaw ⟨B,hL.1⟩ hK
      let D0 := L.toDiagonalLaw ⟨B,hL.2.1⟩
      ∀ (n : ℕ) (S : Profile (Fin n)) (i : Fin n) (z : ℂ) (x : IndependentStars P0 D0 n),
        Integrable (fun p => Real.exp ((1/192:ℝ)*
          |Real.log ‖characteristicDeterminant (reciprocalMatrix P0 D0 S
            (assembleOwnedStars P0 D0 (Function.update x i p.1))) z‖-
           Real.log ‖characteristicDeterminant (reciprocalMatrix P0 D0 S
            (assembleOwnedStars P0 D0 (Function.update x i p.2))) z‖|))
              ((starMeasure P0 D0 (Fin n)).prod (starMeasure P0 D0 (Fin n))) ∧
        (∫ p, Real.exp ((1/192:ℝ)*
          |Real.log ‖characteristicDeterminant (reciprocalMatrix P0 D0 S
            (assembleOwnedStars P0 D0 (Function.update x i p.1))) z‖-
           Real.log ‖characteristicDeterminant (reciprocalMatrix P0 D0 S
            (assembleOwnedStars P0 D0 (Function.update x i p.2))) z‖|)
              ∂(starMeasure P0 D0 (Fin n)).prod (starMeasure P0 D0 (Fin n))) ≤ K := by
  obtain ⟨A,hA,hSB⟩ := supportLaw_star_full_smallBall_uniform P D B hM
  obtain ⟨V,hV,hSecond⟩ := supportLaw_star_secondMoment_upper_uniform P D B hM
  refine ⟨3+V+A,by linarith,?_⟩
  intro L hL hK P0 D0 n S i z x
  obtain ⟨c,hc⟩ := characteristicDeterminant_ownedStar_representation P0 D0 S i z
    (assembleOwnedStars P0 D0 x)
  have hrep (y : StarCoordinates P0 D0 (Fin n)) :
      characteristicDeterminant (reciprocalMatrix P0 D0 S
        (assembleOwnedStars P0 D0 (Function.update x i y))) z=starPolynomialEval P0 D0 c y := by
    rw [assembleOwnedStars_update]
    exact hc y
  simp_rw [hrep]
  by_cases hzero : c=0
  · subst c
    simp only [starPolynomialEval,Pi.zero_apply,zero_mul,Finset.sum_const_zero,norm_zero,
      Real.log_zero,sub_self,abs_zero,mul_zero,Real.exp_zero]
    refine ⟨integrable_const 1,?_⟩
    simp only [integral_const,probReal_univ,one_smul]
    linarith
  · have hs : HasPowerSmallBall (starMeasure P0 D0 (Fin n))
        (fun y => starPolynomialEval P0 D0 c y/(starPaperM P0 D0 c:ℂ)) A (1/48) := by
      simpa only [P0,D0,starMeasure_toSupportLaws,starPolynomialEval_toSupportLaws,
        starPaperM_toSupportLaws] using! hSB c hzero L hL
    have hm : (∫ y, ‖starPolynomialEval P0 D0 c y‖^2 ∂starMeasure P0 D0 (Fin n)) ≤
        V*(starPaperM P0 D0 c)^2 := by
      simpa only [P0,D0,starMeasure_toSupportLaws,starPolynomialEval_toSupportLaws,
        starPaperM_toSupportLaws,starPaperM_sq] using! (hSecond c L hL).2
    have hh := star_log_resampling_from_paper_secondMoment P0 D0 c hzero (by linarith) hs hm
    exact ⟨hh.1,hh.2.trans (by linarith)⟩

end EllipticLaw
