module

public import EllipticLaw.Appendix.UniformProjectedPairBounds
public import EllipticLaw.Appendix.UniformProjectedDiagonalBounds
public import EllipticLaw.Appendix.StarSupportFeatures

/-! # Real projections of the restricted-star coefficient representation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure RealStarCoefficients (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [LT ι] where
  diagonal : Fin D.dim → ℝ
  linear : ι → Fin P.dim → ℝ
  quadratic : ι → ℂ
  cross : OrderedEdge ι → Fin P.dim → Fin P.dim → ℝ

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def realStarBlockLawFamily (P : PairLaw) (D : DiagonalLaw) (m : Option ℕ) :
    (b : Option ι) → Measure (starBlockCoordinates P D b)
  | none => D.coordinateLawFamily m
  | some _ => P.coordinateLawFamily m

instance realStarBlockLawFamily_probability (m : Option ℕ) (b : Option ι) :
    IsProbabilityMeasure (realStarBlockLawFamily P D m b) := by cases b <;> dsimp [realStarBlockLawFamily] <;> infer_instance

def RealStarCoefficients.blockFunction (c : RealStarCoefficients P D ι) :
    (b : Option ι) → starBlockCoordinates P D b → ℝ
  | none => realCoordinateProjection c.diagonal
  | some j => P.projectedLocalPolynomial (c.linear j) (c.quadratic j)

def RealStarCoefficients.blockEnergy (c : RealStarCoefficients P D ι) : Option ι → ℝ
  | none => realRowEnergy c.diagonal
  | some j => P.projectedLocalEnergy (c.linear j) (c.quadratic j)

def RealStarCoefficients.localEnergy (c : RealStarCoefficients P D ι) : ℝ :=
  ∑ b, c.blockEnergy b

def RealStarCoefficients.crossEnergy (c : RealStarCoefficients P D ι) : ℝ :=
  ∑ e, ∑ i, ∑ j, (c.cross e i j)^2

def RealStarCoefficients.energy (c : RealStarCoefficients P D ι) : ℝ := c.localEnergy+c.crossEnergy

def RealStarCoefficients.localEval (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → starBlockCoordinates P D b) : ℝ := ∑ b, c.blockFunction b (x b)

def RealStarCoefficients.crossEval (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → starBlockCoordinates P D b) : ℝ :=
  ∑ e, ∑ i, ∑ j, c.cross e i j*x (some e.1.1) i*x (some e.1.2) j

def RealStarCoefficients.eval (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → starBlockCoordinates P D b) : ℝ := c.localEval x+c.crossEval x

theorem RealStarCoefficients.blockEnergy_nonneg (c : RealStarCoefficients P D ι) (b : Option ι) :
    0 ≤ c.blockEnergy b := by
  cases b with
  | none => exact realRowEnergy_nonneg _
  | some j => exact add_nonneg (realRowEnergy_nonneg _) (P.projectedProductEnergy_nonneg _)

theorem RealStarCoefficients.localEnergy_nonneg (c : RealStarCoefficients P D ι) : 0 ≤ c.localEnergy :=
  Finset.sum_nonneg (fun b _ => c.blockEnergy_nonneg b)

theorem RealStarCoefficients.crossEnergy_nonneg (c : RealStarCoefficients P D ι) : 0 ≤ c.crossEnergy := by
  unfold crossEnergy
  positivity

theorem RealStarCoefficients.blockFunction_measurable (c : RealStarCoefficients P D ι) (b : Option ι) :
    Measurable (c.blockFunction b) := by
  cases b with
  | none => unfold blockFunction realCoordinateProjection; fun_prop
  | some j =>
    have hU : Measurable P.U := P.U.continuous_of_finiteDimensional.measurable
    have hV : Measurable P.V := P.V.continuous_of_finiteDimensional.measurable
    unfold blockFunction PairLaw.projectedLocalPolynomial realCoordinateProjection
    fun_prop

theorem RealStarCoefficients.blockFunction_zero (c : RealStarCoefficients P D ι) (b : Option ι)
    (h : c.blockEnergy b = 0) (x : starBlockCoordinates P D b) : c.blockFunction b x = 0 := by
  cases b with
  | none => exact realCoordinateProjection_zero_of_energy_zero _ h x
  | some j => exact P.projectedLocal_zero_of_energy_zero _ _ h x

end EllipticLaw
