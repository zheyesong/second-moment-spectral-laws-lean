module

public import EllipticLaw.Appendix.StarCutPolynomial
public import EllipticLaw.Appendix.NumericStarGroupConcentration
public import EllipticLaw.Appendix.LargeCrossSmallBall

/-! # The large-cross case for the actual original and approximating star laws -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realStar_large_cross_probability (P : PairLaw) (D : DiagonalLaw) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (m : Option ℕ) (w s : ℝ), 0 < s →
      s^(2/3:ℝ) ≤ c.crossEnergy →
      (Measure.pi (realStarBlockLawFamily P D m)).real {x | |c.eval x-w| ≤ s} ≤ B*s^(1/24:ℝ) := by
  obtain ⟨C,hC,hProj⟩ := numericStar_group_projection_smallBall P D
  obtain ⟨B,hB,hLarge⟩ := quadratic_large_cross_probability hC
  refine ⟨B,hB,?_⟩
  intro ι _ _ c m w s hs hCross
  classical
  obtain ⟨J,hJ⟩ := c.exists_cutMatrix_energy
  let F := starCutBlocks J
  let d := starNumericDimension P D (ι := ι)
  let ν := starNumericBlockLaw P D m (ι := ι)
  let μL := concatenatedCoordinateLaw (fun b : {b : Option ι // b ∈ F} => d b.1) (fun b => ν b.1)
  let μR := concatenatedCoordinateLaw (fun b : {b : Option ι // b ∉ F} => d b.1) (fun b => ν b.1)
  let T := (starNumericBlocksEquiv P D (ι := ι)).trans (starCutNumericEquiv P D J)
  have hT : MeasurePreserving T (Measure.pi (realStarBlockLawFamily P D m)) (μL.prod μR) :=
    (splitConcatenatedEquiv_measurePreserving d F ν).comp (starNumericBlocks_measurePreserving P D m)
  have hEnergy : s^(2/3:ℝ)/2 ≤ matrixRowEnergy (c.cutMatrix J) :=
    (div_le_div_of_nonneg_right hCross (by norm_num)).trans hJ
  have hLp := hProj m (fun b : {b : Option ι // b ∈ F} => b.1)
  have hRp := hProj m (fun b : {b : Option ι // b ∉ F} => b.1)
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
