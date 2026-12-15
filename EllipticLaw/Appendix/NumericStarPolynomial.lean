module

public import EllipticLaw.Appendix.StarCutIndices
public import EllipticLaw.Appendix.CoordinateBlockMask

/-! # A real star polynomial in numeric coordinates and its cut alternation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def RealStarCoefficients.numericLocalEval (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) : ℝ :=
  ∑ b, c.blockFunction b ((starNumericBlockEquiv P D b).symm (x b))

def RealStarCoefficients.numericCrossTerm (c : RealStarCoefficients P D ι) (e : OrderedEdge ι)
    (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) : ℝ :=
  ∑ i, ∑ j, c.cross e i j*x (some e.1.1) i*x (some e.1.2) j

def RealStarCoefficients.numericCrossEval (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) : ℝ :=
  ∑ e, c.numericCrossTerm e x

def RealStarCoefficients.numericEval (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) : ℝ :=
  c.numericLocalEval x+c.numericCrossEval x

def RealStarCoefficients.numericCutEval (c : RealStarCoefficients P D ι) (J : Finset ι)
    (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) : ℝ :=
  ∑ e, if edgeCrosses J e then c.numericCrossTerm e x else 0

theorem RealStarCoefficients.numericEval_eq (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) :
    c.numericEval x = c.eval ((starNumericBlocksEquiv P D).symm x) := rfl

theorem RealStarCoefficients.eval_measurable (c : RealStarCoefficients P D ι) : Measurable c.eval := by
  have hFn := c.blockFunction_measurable
  have hL : Measurable c.localEval := by unfold localEval; fun_prop
  have hC : Measurable c.crossEval := by unfold crossEval; fun_prop
  exact hL.add hC

theorem RealStarCoefficients.numericEval_measurable (c : RealStarCoefficients P D ι) : Measurable c.numericEval := by
  have he : c.numericEval = c.eval ∘ (starNumericBlocksEquiv P D).symm := funext c.numericEval_eq
  rw [he]
  exact c.eval_measurable.comp (starNumericBlocksEquiv P D).symm.measurable

theorem RealStarCoefficients.numericLocal_mask_alternation (c : RealStarCoefficients P D ι)
    (J : Finset ι) (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) :
    c.numericLocalEval x-c.numericLocalEval (maskCoordinateBlocks _ (starCutBlocks J) x)-
      c.numericLocalEval (maskOutsideCoordinateBlocks _ (starCutBlocks J) x)+c.numericLocalEval 0 = 0 := by
  exact single_block_sum_mask_alternation (starNumericDimension P D) (starCutBlocks J)
    (fun b y => c.blockFunction b ((starNumericBlockEquiv P D b).symm y)) x

theorem RealStarCoefficients.numericCrossTerm_mask_alternation (c : RealStarCoefficients P D ι)
    (J : Finset ι) (e : OrderedEdge ι) (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) :
    c.numericCrossTerm e x-c.numericCrossTerm e (maskCoordinateBlocks _ (starCutBlocks J) x)-
      c.numericCrossTerm e (maskOutsideCoordinateBlocks _ (starCutBlocks J) x)+c.numericCrossTerm e 0 =
      if edgeCrosses J e then c.numericCrossTerm e x else 0 := by
  by_cases hi : e.1.1 ∈ J <;> by_cases hj : e.1.2 ∈ J <;>
    simp [numericCrossTerm,maskCoordinateBlocks,maskOutsideCoordinateBlocks,edgeCrosses,hi,hj]

theorem RealStarCoefficients.numericCross_mask_alternation (c : RealStarCoefficients P D ι)
    (J : Finset ι) (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) :
    c.numericCrossEval x-c.numericCrossEval (maskCoordinateBlocks _ (starCutBlocks J) x)-
      c.numericCrossEval (maskOutsideCoordinateBlocks _ (starCutBlocks J) x)+c.numericCrossEval 0 = c.numericCutEval J x := by
  have hh := Finset.sum_congr rfl (fun e (_ : e ∈ Finset.univ) => c.numericCrossTerm_mask_alternation J e x)
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,numericCrossEval,numericCutEval] using hh

theorem RealStarCoefficients.numeric_mask_alternation (c : RealStarCoefficients P D ι)
    (J : Finset ι) (x : (b : Option ι) → Coordinates (starNumericDimension P D b)) :
    c.numericEval x-c.numericEval (maskCoordinateBlocks _ (starCutBlocks J) x)-
      c.numericEval (maskOutsideCoordinateBlocks _ (starCutBlocks J) x)+c.numericEval 0 = c.numericCutEval J x := by
  have hL := c.numericLocal_mask_alternation J x
  have hC := c.numericCross_mask_alternation J x
  dsimp only [numericEval]
  linarith

end EllipticLaw
