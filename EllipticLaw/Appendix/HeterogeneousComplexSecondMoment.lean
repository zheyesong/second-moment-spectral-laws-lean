module

public import EllipticLaw.Appendix.StarRealProjection
public import EllipticLaw.Appendix.HeterogeneousRealSecondMoment
public import EllipticLaw.Appendix.ComplexStarSecondMoment

/-! # One variance upper bound in the paper's scale for the entire approximation family -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_star_variance_upper_uniform (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B0 M →
      Integrable (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2) (heterogeneousStarMeasure F) ∧
      (∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(heterogeneousStarMeasure F)) ≤ V*starPaperBSq P D c := by
  obtain ⟨V,hV,hReal⟩ := heterogeneous_realStar_secondMoment_uniform P D B0 hM
  refine ⟨V,hV,?_⟩
  intro ι _ _ c F hF
  let μ := Measure.pi ((heterogeneousBlockMeasure F))
  let qR := starRealProjection P D c 1
  let qI := starRealProjection P D c (-Complex.I)
  obtain ⟨hRi,hRb⟩ := hReal qR F hF
  obtain ⟨hIi,hIb⟩ := hReal qI F hF
  have hFn : Measurable (fun ω => ‖starPolynomialEval P D c ω-c .constant‖^2) :=
    ((starPolynomialEval_continuous P D c).measurable.sub_const _).norm.pow_const 2
  have hPiIntegral : Integrable (fun x => ‖starPolynomialEval P D c (starBlockSampleEquiv P D ι x)-c .constant‖^2) μ := by
    have he := funext (starRealProjection_norm_square P D c)
    rw [he]
    exact hRi.add hIi
  have hMP := heterogeneousBlockSample_measurePreserving F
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
