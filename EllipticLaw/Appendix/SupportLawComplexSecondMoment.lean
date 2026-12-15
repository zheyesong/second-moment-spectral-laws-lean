module

public import EllipticLaw.Appendix.StarRealProjection
public import EllipticLaw.Appendix.SupportLawRealSecondMoment
public import EllipticLaw.Appendix.ComplexStarSecondMoment

/-! # One variance upper bound in the paper's scale for the entire approximation family -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem supportLaw_star_variance_upper_uniform (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (L : StarSupportLaw P D), HasStarLawEnvelope L B0 M →
      Integrable (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2) (L.starMeasure ι) ∧
      (∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(L.starMeasure ι)) ≤ V*starPaperBSq P D c := by
  obtain ⟨V,hV,hReal⟩ := supportLaw_realStar_secondMoment_uniform P D B0 hM
  refine ⟨V,hV,?_⟩
  intro ι _ _ c L hL
  let μ := Measure.pi (L.blockMeasure (ι := ι))
  let qR := starRealProjection P D c 1
  let qI := starRealProjection P D c (-Complex.I)
  obtain ⟨hRi,hRb⟩ := hReal qR L hL
  obtain ⟨hIi,hIb⟩ := hReal qI L hL
  have hFn : Measurable (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2) :=
    ((starPolynomialEval_continuous P D c).measurable.sub_const _).norm.pow_const 2
  have hPiIntegral : Integrable (fun x => ‖starPolynomialEval P D c (starBlockSampleEquiv P D ι x)-c .constant‖^2) μ := by
    have he := funext (starRealProjection_norm_square P D c)
    rw [he]
    exact hRi.add hIi
  have hMP := L.blockSample_measurePreserving ι
  refine ⟨(hMP.integrable_comp hFn.aestronglyMeasurable).mp hPiIntegral,?_⟩
  rw [← hMP.integral_comp' (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2)]
  calc
    _ = (∫ x, qR.eval x^2 ∂μ)+(∫ x, qI.eval x^2 ∂μ) := by
      simp_rw [starRealProjection_norm_square]
      exact integral_add hRi hIi
    _ ≤ V*qR.energy+V*qI.energy := add_le_add hRb hIb
    _ = V*starPaperBSq P D c := by
      rw [← mul_add,starRealProjection_energy_split]

end EllipticLaw
