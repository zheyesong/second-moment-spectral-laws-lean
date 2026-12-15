module

public import EllipticLaw.Appendix.CoupledStarLocalIdentity

/-! # Appendix A.4: the coupled-star mean-square bound in coefficient energy -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} (C : StarSupportCoupling P D)

def StarSupportCoupling.totalCoordinateProductError : ℝ :=
  C.pairCoordinateError + C.pairProductError + C.diagonalCoordinateError

def StarSupportCoupling.coordinateMomentFactor : ℝ :=
  2 * (1 + C.pairFirstCoordinateMoment + C.pairSecondCoordinateMoment)

theorem StarSupportCoupling.totalCoordinateProductError_nonneg : 0 ≤ C.totalCoordinateProductError :=
  add_nonneg (add_nonneg C.pairCoordinateError_nonneg C.pairProductError_nonneg) C.diagonalCoordinateError_nonneg

theorem StarSupportCoupling.coordinateMomentFactor_pos : 0 < C.coordinateMomentFactor := by
  unfold coordinateMomentFactor
  nlinarith [C.pairFirstCoordinateMoment_nonneg, C.pairSecondCoordinateMoment_nonneg]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem coupledStarLocalError_energy_bound (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) :
    coupledStarLocalError C c g ≤ C.coordinateMomentFactor * C.totalCoordinateProductError *
      starComponentEnergy P D c g := by
  have he := starComponentEnergy_nonneg P D c g
  have herr := C.totalCoordinateProductError_nonneg
  have h1 := C.pairCoordinateError_nonneg
  have h2 := C.pairProductError_nonneg
  have h0 := C.diagonalCoordinateError_nonneg
  have hm1 := C.pairFirstCoordinateMoment_nonneg
  have hm2 := C.pairSecondCoordinateMoment_nonneg
  have hK1 : 1 ≤ C.coordinateMomentFactor := by unfold StarSupportCoupling.coordinateMomentFactor; linarith
  have hK2 : 2 ≤ C.coordinateMomentFactor := by unfold StarSupportCoupling.coordinateMomentFactor; linarith
  have hKb : 2 * (C.pairFirstCoordinateMoment + C.pairSecondCoordinateMoment) ≤ C.coordinateMomentFactor := by
    unfold StarSupportCoupling.coordinateMomentFactor
    linarith
  have hE0 : C.diagonalCoordinateError ≤ C.totalCoordinateProductError := by
    unfold StarSupportCoupling.totalCoordinateProductError
    linarith
  have hE12 : C.pairCoordinateError + C.pairProductError ≤ C.totalCoordinateProductError := by
    unfold StarSupportCoupling.totalCoordinateProductError
    linarith
  have hE1 : C.pairCoordinateError ≤ C.totalCoordinateProductError := by
    unfold StarSupportCoupling.totalCoordinateProductError
    linarith
  cases g with
  | constant =>
    dsimp only [coupledStarLocalError]
    exact mul_nonneg (mul_nonneg C.coordinateMomentFactor_pos.le herr) he
  | diagonal =>
    dsimp only [starComponentEnergy] at he ⊢
    calc
      _ ≤ coefficientEnergy (fun i => c (.diagonal i)) * C.diagonalCoordinateError :=
        C.diagonalLocal_difference_error_bound _
      _ ≤ coefficientEnergy (fun i => c (.diagonal i)) * C.totalCoordinateProductError :=
        mul_le_mul_of_nonneg_left hE0 he
      _ ≤ _ := by nlinarith [mul_nonneg herr he]
  | pair j =>
    dsimp only [starComponentEnergy] at he ⊢
    calc
      _ ≤ 2 * localCoefficientEnergy (starPairCoefficients P D c j) *
          (C.pairCoordinateError + C.pairProductError) := C.pairLocal_difference_error_bound _
      _ ≤ 2 * localCoefficientEnergy (starPairCoefficients P D c j) * C.totalCoordinateProductError := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg herr he]
  | cross e =>
    dsimp only [starComponentEnergy] at he ⊢
    calc
      _ ≤ 2 * coefficientEnergy (starCrossCoefficients P D c e) * C.pairCoordinateError *
          (C.pairFirstCoordinateMoment + C.pairSecondCoordinateMoment) := C.cross_difference_error_bound _
      _ ≤ 2 * coefficientEnergy (starCrossCoefficients P D c e) * C.totalCoordinateProductError *
          (C.pairFirstCoordinateMoment + C.pairSecondCoordinateMoment) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg herr he]

theorem coupledStar_error_energy_bound (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) ≤
      C.coordinateMomentFactor * C.totalCoordinateProductError * coefficientEnergy c := by
  rw [coupledStar_error_eq_localSum, starFeatureEnergy_eq_componentSum P D c, Finset.mul_sum]
  exact Finset.sum_le_sum (fun g _ => coupledStarLocalError_energy_bound C c g)

/-- The constant coefficient cancels; the precise paper `B^2` controls the error. -/
theorem coupledStar_error_paperBSq_bound (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) ≤
      (C.coordinateMomentFactor / min 1 P.productMatrixEnergy) *
        C.totalCoordinateProductError * starPaperBSq P D c := by
  have hlo : 0 < min 1 P.productMatrixEnergy := lt_min zero_lt_one P.productMatrixEnergy_pos
  have h := coupledStar_error_energy_bound C (removeStarConstant P D c)
  have hi : (∫ x, ‖starPolynomialEval P D (removeStarConstant P D c) (coupledStarLeft x) -
      starPolynomialEval P D (removeStarConstant P D c) (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) =
      ∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [starPolynomial_removeConstant, starPolynomial_removeConstant]
    congr 2
    ring
  rw [hi] at h
  have hw := (starPaperMSq_energy_bounds P D (removeStarConstant P D c)).1
  rw [starPaperMSq_removeConstant] at hw
  have he : coefficientEnergy (removeStarConstant P D c) ≤ starPaperBSq P D c / min 1 P.productMatrixEnergy :=
    (le_div_iff₀ hlo).mpr (by simpa only [mul_comm] using hw)
  calc
    _ ≤ C.coordinateMomentFactor * C.totalCoordinateProductError *
        coefficientEnergy (removeStarConstant P D c) := h
    _ ≤ C.coordinateMomentFactor * C.totalCoordinateProductError *
        (starPaperBSq P D c / min 1 P.productMatrixEnergy) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg C.coordinateMomentFactor_pos.le C.totalCoordinateProductError_nonneg)
    _ = _ := by ring

end EllipticLaw
