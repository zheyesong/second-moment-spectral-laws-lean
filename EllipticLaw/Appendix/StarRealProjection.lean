module

public import EllipticLaw.Appendix.RealStarScaling
public import EllipticLaw.Appendix.StarPaperScale

/-! # Exact real and imaginary projected coefficients of the paper's star space -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

def starRealProjection (c : StarFeatureIndex ι P.dim D.dim → ℂ) (α : ℂ) : RealStarCoefficients P D ι where
  diagonal i := (α*c (.diagonal i)).re
  linear j i := (α*c (.linear j i)).re
  quadratic j := α*c (.within j)
  cross e i j := (α*c (.cross e i j)).re

theorem complex_mul_real_re (z : ℂ) (r : ℝ) : (z*(r:ℂ)).re = z.re*r := by
  simp [Complex.mul_re]

theorem starRealProjection_eval (c : StarFeatureIndex ι P.dim D.dim → ℂ) (α : ℂ)
    (x : (b : Option ι) → starBlockCoordinates P D b) :
    (starRealProjection P D c α).eval x =
      (α*(starPolynomialEval P D c (starBlockSampleEquiv P D ι x)-c .constant)).re := by
  have hCancel : starPolynomialEval P D c (starBlockSampleEquiv P D ι x)-c .constant =
      diagonalLocalFunction D (fun i => c (.diagonal i)) (x none) +
      (∑ j, pairLocalFunction P (starPairCoefficients P D c j) (x (some j))) +
      ∑ e, crossLocalFunction P P (starCrossCoefficients P D c e) (x (some e.1.1),x (some e.1.2)) := by
    rw [starPolynomialEval_explicit,starBlockSampleEquiv_apply]
    ring
  rw [hCancel]
  simp only [RealStarCoefficients.eval,RealStarCoefficients.localEval,RealStarCoefficients.crossEval,
    Fintype.sum_option,RealStarCoefficients.blockFunction,PairLaw.projectedLocalPolynomial,
    realCoordinateProjection,starRealProjection,diagonalLocalFunction,
    pairLocalFunction,starPairCoefficients,crossLocalFunction,starCrossCoefficients,coordinateLinearForm,
    coordinateBilinearForm,Finset.sum_add_distrib,mul_add,Finset.mul_sum,Complex.add_re,Complex.re_sum,
    ← mul_assoc,complex_mul_real_re]

theorem neg_I_mul_re (z : ℂ) : (-Complex.I*z).re = z.im := by
  simp [Complex.mul_re]

theorem complex_re_im_sq (z : ℂ) : z.re^2+z.im^2 = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem starRealProjection_energy_split (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (starRealProjection P D c 1).energy+(starRealProjection P D c (-Complex.I)).energy = starPaperBSq P D c := by
  simp only [RealStarCoefficients.energy,RealStarCoefficients.localEnergy,RealStarCoefficients.blockEnergy,
    Fintype.sum_option,starRealProjection,PairLaw.projectedLocalEnergy,realRowEnergy,
    PairLaw.projectedProductEnergy,RealStarCoefficients.crossEnergy,one_mul,mul_assoc,neg_I_mul_re,
    starPaperBSq,coefficientEnergy,starCrossCoefficients,Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib,← complex_re_im_sq]
  abel

end EllipticLaw
