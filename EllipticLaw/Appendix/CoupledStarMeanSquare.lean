module

public import EllipticLaw.Appendix.CouplingAmbientErrors

/-! # Appendix A.4: the actual coupled-star L2 estimate in the paper's distances -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw}

def starTransportSquareConstant (P : PairLaw) (D : DiagonalLaw) : ℝ :=
  supportTransportMomentControl P * supportTransportErrorControl P D / min 1 P.productMatrixEnergy

theorem starTransportSquareConstant_pos (P : PairLaw) (D : DiagonalLaw) :
    0 < starTransportSquareConstant P D :=
  div_pos (mul_pos (supportTransportMomentControl_pos P) (supportTransportErrorControl_pos P D))
    (lt_min zero_lt_one P.productMatrixEnergy_pos)

def StarSupportCoupling.pairDistance (C : StarSupportCoupling P D) : ℝ := Real.sqrt C.ambientPairError

def StarSupportCoupling.diagonalDistance (C : StarSupportCoupling P D) : ℝ := Real.sqrt C.diagonalLabelError

theorem StarSupportCoupling.pairDistance_nonneg (C : StarSupportCoupling P D) : 0 ≤ C.pairDistance := Real.sqrt_nonneg _
theorem StarSupportCoupling.diagonalDistance_nonneg (C : StarSupportCoupling P D) : 0 ≤ C.diagonalDistance := Real.sqrt_nonneg _

theorem StarSupportCoupling.pairDistance_sq (C : StarSupportCoupling P D) :
    C.pairDistance ^ 2 = C.ambientPairError := Real.sq_sqrt C.ambientPairError_nonneg

theorem StarSupportCoupling.diagonalDistance_sq (C : StarSupportCoupling P D) :
    C.diagonalDistance ^ 2 = C.diagonalLabelError := Real.sq_sqrt C.diagonalLabelError_nonneg

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The coefficient-level L2 estimate from A.4. Its constant depends only on the fixed support maps. -/
theorem coupledStar_error_ambient_bound (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) ≤
      starTransportSquareConstant P D * (C.ambientPairError + C.diagonalLabelError) * starPaperBSq P D c := by
  have hlo : 0 < min 1 P.productMatrixEnergy := lt_min zero_lt_one P.productMatrixEnergy_pos
  have hM := C.coordinateMomentFactor_pos.le
  have hE := C.totalCoordinateProductError_nonneg
  have hB := starPaperBSq_nonneg P D c
  calc
    _ ≤ (C.coordinateMomentFactor / min 1 P.productMatrixEnergy) *
        C.totalCoordinateProductError * starPaperBSq P D c := coupledStar_error_paperBSq_bound C c
    _ ≤ (supportTransportMomentControl P / min 1 P.productMatrixEnergy) *
        (supportTransportErrorControl P D * (C.ambientPairError + C.diagonalLabelError)) * starPaperBSq P D c := by
      gcongr
      · exact div_nonneg (supportTransportMomentControl_pos P).le hlo.le
      · exact C.coordinateMomentFactor_le_support
      · exact C.totalCoordinateProductError_le_ambient
    _ = _ := by unfold starTransportSquareConstant; ring

theorem coupledStar_error_distance_bound (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) ≤
      starTransportSquareConstant P D * (C.pairDistance + C.diagonalDistance) ^ 2 * starPaperBSq P D c := by
  have hd : C.ambientPairError + C.diagonalLabelError ≤ (C.pairDistance + C.diagonalDistance) ^ 2 := by
    nlinarith [C.pairDistance_sq, C.diagonalDistance_sq,
      mul_nonneg C.pairDistance_nonneg C.diagonalDistance_nonneg]
  exact (coupledStar_error_ambient_bound C c).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (starTransportSquareConstant_pos P D).le)
      (starPaperBSq_nonneg P D c))

theorem boundedStarSupportCoupling_pairDistance (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    (boundedStarSupportCoupling P D n).pairDistance = P.approximationDistance n := rfl

theorem boundedStarSupportCoupling_diagonalDistance (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    (boundedStarSupportCoupling P D n).diagonalDistance = D.approximationDistance n := rfl

theorem boundedStar_meanSquare_error_rate_tendsto (P : PairLaw) (D : DiagonalLaw) :
    Tendsto (fun n => starTransportSquareConstant P D *
      (P.approximationDistance n + D.approximationDistance n) ^ 2) atTop (nhds 0) := by
  have h := ((approximationDistance_sum_tendsto P D).pow 2).const_mul (starTransportSquareConstant P D)
  simpa only [zero_pow two_ne_zero, mul_zero] using h

end EllipticLaw
