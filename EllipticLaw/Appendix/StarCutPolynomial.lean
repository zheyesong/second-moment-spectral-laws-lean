module

public import EllipticLaw.Appendix.StarCutBilinear

/-! # Two independent groups give the actual star polynomial as a bilinear perturbation -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def RealStarCoefficients.cutLeftEval (c : RealStarCoefficients P D ι) (J : Finset ι)
    (y : StarCutLeftVector P D J) : ℂ :=
  (c.numericEval ((starCutNumericEquiv P D J).symm (y,0)):ℂ)

def RealStarCoefficients.cutRightEval (c : RealStarCoefficients P D ι) (J : Finset ι)
    (z : StarCutRightVector P D J) : ℂ :=
  (c.numericEval ((starCutNumericEquiv P D J).symm (0,z))-c.numericEval 0:ℝ)

theorem RealStarCoefficients.cutLeftEval_measurable (c : RealStarCoefficients P D ι) (J : Finset ι) :
    Measurable (c.cutLeftEval J) := by
  exact Complex.measurable_ofReal.comp (c.numericEval_measurable.comp
    ((starCutNumericEquiv P D J).symm.measurable.comp (measurable_id.prodMk measurable_const)))

theorem RealStarCoefficients.cutRightEval_measurable (c : RealStarCoefficients P D ι) (J : Finset ι) :
    Measurable (c.cutRightEval J) := by
  exact Complex.measurable_ofReal.comp ((c.numericEval_measurable.comp
    ((starCutNumericEquiv P D J).symm.measurable.comp (measurable_const.prodMk measurable_id))).sub_const _)

theorem RealStarCoefficients.cut_decomposition (c : RealStarCoefficients P D ι) (J : Finset ι)
    (y : StarCutLeftVector P D J) (z : StarCutRightVector P D J) :
    (c.numericEval ((starCutNumericEquiv P D J).symm (y,z)):ℂ) =
      c.cutLeftEval J y+c.cutRightEval J z+coordinateBilinearForm (c.cutMatrix J) y z := by
  have h := c.numeric_mask_alternation J ((starCutNumericEquiv P D J).symm (y,z))
  change c.numericEval _-c.numericEval (maskCoordinateBlocks _ _ ((splitConcatenatedEquiv _ _).symm (y,z)))-
    c.numericEval (maskOutsideCoordinateBlocks _ _ ((splitConcatenatedEquiv _ _).symm (y,z)))+c.numericEval 0 = _ at h
  rw [mask_splitConcatenated_left,mask_splitConcatenated_right] at h
  rw [c.numericCutEval_bilinear]
  dsimp only [cutLeftEval,cutRightEval]
  norm_cast
  dsimp only [starCutNumericEquiv] at h ⊢
  linarith

end EllipticLaw
