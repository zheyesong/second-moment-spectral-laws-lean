module

public import EllipticLaw.Appendix.CoupledLocalFunctions

/-! # Appendix A.4: actual local mean-square errors controlled by coefficient energy -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} (C : StarSupportCoupling P D)

def StarSupportCoupling.pairCoordinateError : ℝ :=
  ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖ω.1 - ω.2‖ ^ 2 ∂C.pairCoupling

def StarSupportCoupling.pairProductError : ℝ :=
  ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2 ∂C.pairCoupling

def StarSupportCoupling.diagonalCoordinateError : ℝ :=
  ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖ω.1 - ω.2‖ ^ 2 ∂C.diagonalCoupling

def StarSupportCoupling.pairFirstCoordinateMoment : ℝ :=
  ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖ω.1‖ ^ 2 ∂C.pairCoupling

def StarSupportCoupling.pairSecondCoordinateMoment : ℝ :=
  ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖ω.2‖ ^ 2 ∂C.pairCoupling

theorem StarSupportCoupling.pairCoordinateError_nonneg : 0 ≤ C.pairCoordinateError :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem StarSupportCoupling.pairProductError_nonneg : 0 ≤ C.pairProductError :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem StarSupportCoupling.diagonalCoordinateError_nonneg : 0 ≤ C.diagonalCoordinateError :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem StarSupportCoupling.pairFirstCoordinateMoment_nonneg : 0 ≤ C.pairFirstCoordinateMoment :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem StarSupportCoupling.pairSecondCoordinateMoment_nonneg : 0 ≤ C.pairSecondCoordinateMoment :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem StarSupportCoupling.pairLocal_difference_error_bound (a : PairLocalCoefficients P) :
    (∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖pairLocalFunction P a ω.1 - pairLocalFunction P a ω.2‖ ^ 2 ∂C.pairCoupling) ≤
      2 * localCoefficientEnergy a * (C.pairCoordinateError + C.pairProductError) := by
  have hl := memLp_norm_square_integrable (C.pairLocalDifference_memLp a)
  have hc := memLp_norm_square_integrable C.pairCoordinateDifference_memLp
  have hp := memLp_norm_square_integrable C.productDifference_memLp
  have h := integral_mono hl ((hc.add hp).const_mul (2 * localCoefficientEnergy a))
    (fun ω => pairLocalFunction_difference_bound P a ω.1 ω.2)
  rw [integral_const_mul, integral_add' hc hp] at h
  exact h

theorem StarSupportCoupling.diagonalLocal_difference_error_bound (a : Fin D.dim → ℂ) :
    (∫ ω : Coordinates D.dim × Coordinates D.dim,
      ‖diagonalLocalFunction D a ω.1 - diagonalLocalFunction D a ω.2‖ ^ 2 ∂C.diagonalCoupling) ≤
      coefficientEnergy a * C.diagonalCoordinateError := by
  have hl := memLp_norm_square_integrable (C.diagonalLocalDifference_memLp a)
  have hc := memLp_norm_square_integrable C.diagonalCoordinateDifference_memLp
  have h := integral_mono hl (hc.const_mul (coefficientEnergy a))
    (fun ω => coordinateLinearForm_difference_bound a ω.1 ω.2)
  rw [integral_const_mul] at h
  exact h

theorem StarSupportCoupling.cross_difference_error_bound (a : CrossCoefficients P P) :
    (∫ ω : (Coordinates P.dim × Coordinates P.dim) × (Coordinates P.dim × Coordinates P.dim),
      ‖crossLocalFunction P P a (ω.1.1, ω.2.1) - crossLocalFunction P P a (ω.1.2, ω.2.2)‖ ^ 2
        ∂C.pairCoupling.prod C.pairCoupling) ≤
      2 * coefficientEnergy a * C.pairCoordinateError *
        (C.pairFirstCoordinateMoment + C.pairSecondCoordinateMoment) := by
  have hl := memLp_norm_square_integrable (C.crossDifference_memLp a)
  have hc := memLp_norm_square_integrable C.pairCoordinateDifference_memLp
  have h1 := memLp_norm_square_integrable C.pairFirst_memLp
  have h2 := memLp_norm_square_integrable C.pairSecond_memLp
  have hr1 := hc.mul_prod h1
  have hr2 := h2.mul_prod hc
  have h := integral_mono hl ((hr1.add hr2).const_mul (2 * coefficientEnergy a))
    (fun ω => coordinateBilinearForm_difference_bound (fun i k => a (i, k)) ω.1.1 ω.1.2 ω.2.1 ω.2.2)
  rw [integral_const_mul, integral_add' hr1 hr2,
    integral_prod_mul (fun ω : Coordinates P.dim × Coordinates P.dim => ‖ω.1 - ω.2‖ ^ 2)
      (fun ω : Coordinates P.dim × Coordinates P.dim => ‖ω.1‖ ^ 2),
    integral_prod_mul (fun ω : Coordinates P.dim × Coordinates P.dim => ‖ω.2‖ ^ 2)
      (fun ω : Coordinates P.dim × Coordinates P.dim => ‖ω.1 - ω.2‖ ^ 2)] at h
  dsimp only [pairCoordinateError, pairFirstCoordinateMoment, pairSecondCoordinateMoment]
  nlinarith

end EllipticLaw
