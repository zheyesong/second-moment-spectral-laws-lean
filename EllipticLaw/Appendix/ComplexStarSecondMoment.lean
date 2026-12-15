module

public import EllipticLaw.Appendix.StarRealProjection
public import EllipticLaw.Appendix.RealStarSecondMoment

/-! # One variance upper bound in the paper's scale for the entire approximation family -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem starRealProjection_norm_square (P : PairLaw) (D : DiagonalLaw)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (x : (b : Option ι) → starBlockCoordinates P D b) :
    ‖starPolynomialEval P D c (starBlockSampleEquiv P D ι x)-c .constant‖^2 =
      (starRealProjection P D c 1).eval x^2+(starRealProjection P D c (-Complex.I)).eval x^2 := by
  rw [starRealProjection_eval,starRealProjection_eval,one_mul,neg_I_mul_re]
  exact (complex_re_im_sq _).symm

theorem star_variance_upper_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (m : Option ℕ),
      Integrable (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2) (starLawFamily P D m ι) ∧
      (∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(starLawFamily P D m ι)) ≤ V*starPaperBSq P D c := by
  obtain ⟨V,hV,hReal⟩ := realStar_secondMoment_uniform P D
  refine ⟨V,hV,?_⟩
  intro ι _ _ c m
  let μ := Measure.pi (realStarBlockLawFamily P D m (ι := ι))
  let qR := starRealProjection P D c 1
  let qI := starRealProjection P D c (-Complex.I)
  obtain ⟨hRi,hRb⟩ := hReal qR m
  obtain ⟨hIi,hIb⟩ := hReal qI m
  have hFn : Measurable (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2) :=
    ((starPolynomialEval_continuous P D c).measurable.sub_const _).norm.pow_const 2
  have hPiIntegral : Integrable (fun x => ‖starPolynomialEval P D c (starBlockSampleEquiv P D ι x)-c .constant‖^2) μ := by
    have he := funext (starRealProjection_norm_square P D c)
    rw [he]
    exact hRi.add hIi
  have hMP := starLawFamily_blockSample_measurePreserving P D m ι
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
