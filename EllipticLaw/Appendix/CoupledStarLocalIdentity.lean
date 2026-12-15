module

public import EllipticLaw.Appendix.CoupledStarOrthogonality
public import EllipticLaw.Appendix.CoupledLocalErrors

/-! # Appendix A.4: exact coupled-star error as a sum of local errors -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def coupledStarLocalError (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) : ℝ :=
  match g with
  | .constant => 0
  | .diagonal => ∫ ω : Coordinates D.dim × Coordinates D.dim,
      ‖diagonalLocalFunction D (fun i => c (.diagonal i)) ω.1 -
        diagonalLocalFunction D (fun i => c (.diagonal i)) ω.2‖ ^ 2 ∂C.diagonalCoupling
  | .pair j => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖pairLocalFunction P (starPairCoefficients P D c j) ω.1 -
        pairLocalFunction P (starPairCoefficients P D c j) ω.2‖ ^ 2 ∂C.pairCoupling
  | .cross e => ∫ ω : (Coordinates P.dim × Coordinates P.dim) × (Coordinates P.dim × Coordinates P.dim),
      ‖crossLocalFunction P P (starCrossCoefficients P D c e) (ω.1.1, ω.2.1) -
        crossLocalFunction P P (starCrossCoefficients P D c e) (ω.1.2, ω.2.2)‖ ^ 2
          ∂C.pairCoupling.prod C.pairCoupling

theorem coupledStarComponent_error_eq_local (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) :
    (∫ x, ‖starComponent P D c g (coupledStarLeft x) -
      starComponent P D c g (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) =
      coupledStarLocalError C c g := by
  cases g with
  | constant => simp [starComponent_constant, coupledStarLocalError]
  | diagonal =>
    simp_rw [starComponent_diagonal]
    simp only [coupledStarLeft, coupledStarRight, starBlockSampleEquiv_apply]
    exact integral_comp_measurePreserving (measurePreserving_eval C.blockMeasure none)
      (memLp_norm_square_integrable (C.diagonalLocalDifference_memLp _)).aestronglyMeasurable
  | pair j =>
    simp_rw [starComponent_pair]
    simp only [coupledStarLeft, coupledStarRight, starBlockSampleEquiv_apply]
    exact integral_comp_measurePreserving (measurePreserving_eval C.blockMeasure (some j))
      (memLp_norm_square_integrable (C.pairLocalDifference_memLp _)).aestronglyMeasurable
  | cross e =>
    simp_rw [starComponent_cross]
    simp only [coupledStarLeft, coupledStarRight, starBlockSampleEquiv_apply]
    exact integral_comp_measurePreserving
      (measurePreserving_two_evaluations C.blockMeasure (some e.1.1) (some e.1.2)
        (fun h => (ne_of_lt e.2) (Option.some.inj h)))
      (memLp_norm_square_integrable (C.crossDifference_memLp _)).aestronglyMeasurable

theorem coupledStar_error_eq_localSum (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) =
      ∑ g, coupledStarLocalError C c g := by
  rw [coupledStar_difference_secondMoment]
  apply Finset.sum_congr rfl
  intro g _
  exact coupledStarComponent_error_eq_local C c g

end EllipticLaw
