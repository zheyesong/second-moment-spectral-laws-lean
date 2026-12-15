module

public import EllipticLaw.Appendix.StarCutPolynomial
public import EllipticLaw.Appendix.HeterogeneousImprovedProjection
public import EllipticLaw.Appendix.LargeCrossSqrtSmallBall

/-! # The paper's square-root cross split for heterogeneous star laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_realStar_sqrt_large_cross_probability (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B0 M → ∀ w s : ℝ, 0 < s →
      s ≤ c.crossEnergy →
      (Measure.pi ((heterogeneousBlockMeasure F))).real {x | |c.eval x-w| ≤ s} ≤ B*s^(1/24:ℝ) := by
  obtain ⟨C,hC,hProj⟩ := heterogeneous_group_projection_improvedSmallBall P D B0 M
  obtain ⟨B,hB,hLarge⟩ := quadratic_large_cross_sqrt_probability hC
  refine ⟨B,hB,?_⟩
  intro ι _ _ c F hF w s hs hCross
  classical
  obtain ⟨J,hJ⟩ := c.exists_cutMatrix_energy
  let cutSet := starCutBlocks J
  let d := starNumericDimension P D (ι := ι)
  let ν := heterogeneousNumericBlockLaw F
  let μL := concatenatedCoordinateLaw (fun b : {b : Option ι // b ∈ cutSet} => d b.1) (fun b => ν b.1)
  let μR := concatenatedCoordinateLaw (fun b : {b : Option ι // b ∉ cutSet} => d b.1) (fun b => ν b.1)
  let T := (starNumericBlocksEquiv P D (ι := ι)).trans (starCutNumericEquiv P D J)
  have hT : MeasurePreserving T (Measure.pi ((heterogeneousBlockMeasure F))) (μL.prod μR) :=
    (splitConcatenatedEquiv_measurePreserving d cutSet ν).comp (heterogeneousNumericBlocks_measurePreserving F)
  have hEnergy : s/2 ≤ matrixRowEnergy (c.cutMatrix J) :=
    (div_le_div_of_nonneg_right hCross (by norm_num)).trans hJ
  have hLp := hProj F hF (fun b : {b : Option ι // b ∈ cutSet} => b.1)
  have hRp := hProj F hF (fun b : {b : Option ι // b ∉ cutSet} => b.1)
  have hh := hLarge μL μR hLp hRp (c.cutMatrix J) (c.cutLeftEval J) (c.cutRightEval J)
    (c.cutLeftEval_measurable J) (c.cutRightEval_measurable J) (w:ℂ) s hs hEnergy
  let S := {p : StarCutLeftVector P D J × StarCutRightVector P D J |
    ‖c.cutLeftEval J p.1+c.cutRightEval J p.2+coordinateBilinearForm (c.cutMatrix J) p.1 p.2-(w:ℂ)‖ ≤ s}
  have hS : MeasurableSet S := by
    have hL := c.cutLeftEval_measurable J
    have hR := c.cutRightEval_measurable J
    apply measurableSet_le _ measurable_const
    unfold coordinateBilinearForm
    fun_prop
  have hEval (x : (b : Option ι) → starBlockCoordinates P D b) :
      (c.eval x:ℂ) = c.cutLeftEval J (T x).1+c.cutRightEval J (T x).2+
        coordinateBilinearForm (c.cutMatrix J) (T x).1 (T x).2 := by
    rw [← c.cut_decomposition]
    change (c.eval x:ℂ) = (c.numericEval ((starCutNumericEquiv P D J).symm
      ((starCutNumericEquiv P D J) ((starNumericBlocksEquiv P D) x))):ℂ)
    rw [(starCutNumericEquiv P D J).symm_apply_apply,c.numericEval_eq,
      (starNumericBlocksEquiv P D).symm_apply_apply]
  have hPre : T ⁻¹' S = {x | |c.eval x-w| ≤ s} := by
    ext x
    change (‖c.cutLeftEval J (T x).1+c.cutRightEval J (T x).2+
      coordinateBilinearForm (c.cutMatrix J) (T x).1 (T x).2-(w:ℂ)‖ ≤ s) ↔ _
    rw [← hEval x,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rfl
  calc
    _ = (μL.prod μR).real S := by rw [← hT.measureReal_preimage hS.nullMeasurableSet,hPre]
    _ ≤ B*s^(1/24:ℝ) := hh

end EllipticLaw
