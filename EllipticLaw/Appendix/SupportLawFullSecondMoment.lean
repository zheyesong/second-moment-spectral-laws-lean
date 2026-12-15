module

public import EllipticLaw.Appendix.SupportLawComplexSecondMoment

/-! # A full second-moment upper bound over the common support-law envelope -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem supportLaw_star_secondMoment_upper_uniform (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (L : StarSupportLaw P D), HasStarLawEnvelope L B M →
      Integrable (fun x => ‖starPolynomialEval P D c x‖^2) (L.starMeasure ι) ∧
        (∫ x, ‖starPolynomialEval P D c x‖^2 ∂L.starMeasure ι) ≤ K*starPaperMSq P D c := by
  obtain ⟨V,hV,hVar⟩ := supportLaw_star_variance_upper_uniform P D B hM
  refine ⟨2*V+2,by linarith,?_⟩
  intro ι _ _ c L hL
  letI : IsProbabilityMeasure (L.starMeasure ι) := by
    unfold StarSupportLaw.starMeasure
    infer_instance
  obtain ⟨hi,hb⟩ := hVar c L hL
  have hp (x : StarCoordinates P D ι) : ‖starPolynomialEval P D c x‖^2 ≤
      2*‖starPolynomialEval P D c x-c .constant‖^2+2*‖c .constant‖^2 := by
    have hn := norm_add_le (starPolynomialEval P D c x-c .constant) (c .constant)
    have he : starPolynomialEval P D c x-c .constant+c .constant=starPolynomialEval P D c x := by ring
    rw [he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖starPolynomialEval P D c x-c .constant‖-‖c .constant‖)]
  have hupper : Integrable (fun x =>
      2*‖starPolynomialEval P D c x-c .constant‖^2+2*‖c .constant‖^2) (L.starMeasure ι) :=
    (hi.const_mul 2).add (integrable_const _)
  have hf : Integrable (fun x => ‖starPolynomialEval P D c x‖^2) (L.starMeasure ι) := by
    apply hupper.mono' ((starPolynomialEval_continuous P D c).measurable.norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp x)
  refine ⟨hf,?_⟩
  have hh := integral_mono hf hupper hp
  rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  rw [starPaperMSq_eq_constant_add_BSq]
  nlinarith [starPaperBSq_nonneg P D c,sq_nonneg ‖c .constant‖]

end EllipticLaw
