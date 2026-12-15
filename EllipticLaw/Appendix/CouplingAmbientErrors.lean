module

public import EllipticLaw.Appendix.SupportCoordinateBounds
public import EllipticLaw.Appendix.CoupledStarEnergyBound

/-! # Appendix A.4: translate faithful coordinate errors into the paper's ambient distances -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} (C : StarSupportCoupling P D)

def StarSupportCoupling.UError : ℝ :=
  ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 - P.U ω.2‖ ^ 2 ∂C.pairCoupling

def StarSupportCoupling.VError : ℝ :=
  ∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.V ω.1 - P.V ω.2‖ ^ 2 ∂C.pairCoupling

def StarSupportCoupling.diagonalLabelError : ℝ :=
  ∫ ω : Coordinates D.dim × Coordinates D.dim, ‖D.label ω.1 - D.label ω.2‖ ^ 2 ∂C.diagonalCoupling

def StarSupportCoupling.ambientPairError : ℝ := C.UError + C.VError + C.pairProductError

theorem StarSupportCoupling.UError_nonneg : 0 ≤ C.UError := integral_nonneg (fun _ => sq_nonneg _)
theorem StarSupportCoupling.VError_nonneg : 0 ≤ C.VError := integral_nonneg (fun _ => sq_nonneg _)
theorem StarSupportCoupling.diagonalLabelError_nonneg : 0 ≤ C.diagonalLabelError := integral_nonneg (fun _ => sq_nonneg _)

theorem StarSupportCoupling.ambientPairError_nonneg : 0 ≤ C.ambientPairError :=
  add_nonneg (add_nonneg C.UError_nonneg C.VError_nonneg) C.pairProductError_nonneg

theorem StarSupportCoupling.U_difference_memLp :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => P.U ω.1 - P.U ω.2) 2 C.pairCoupling := by
  simpa only [Function.comp_def, Pi.sub_apply] using!
    (C.pairFirst_memLp.continuousLinearMap_comp P.U.toContinuousLinearMap).sub
      (C.pairSecond_memLp.continuousLinearMap_comp P.U.toContinuousLinearMap)

theorem StarSupportCoupling.V_difference_memLp :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => P.V ω.1 - P.V ω.2) 2 C.pairCoupling := by
  simpa only [Function.comp_def, Pi.sub_apply] using!
    (C.pairFirst_memLp.continuousLinearMap_comp P.V.toContinuousLinearMap).sub
      (C.pairSecond_memLp.continuousLinearMap_comp P.V.toContinuousLinearMap)

theorem StarSupportCoupling.label_difference_memLp :
    MemLp (fun ω : Coordinates D.dim × Coordinates D.dim => D.label ω.1 - D.label ω.2)
      2 C.diagonalCoupling := by
  simpa only [Function.comp_def, Pi.sub_apply] using!
    (C.diagonalFirst_memLp.continuousLinearMap_comp D.label.toContinuousLinearMap).sub
      (C.diagonalSecond_memLp.continuousLinearMap_comp D.label.toContinuousLinearMap)

theorem StarSupportCoupling.pairCoordinateError_le_ambient :
    C.pairCoordinateError ≤ P.coordinateControl * (C.UError + C.VError) := by
  have hc := memLp_norm_square_integrable C.pairCoordinateDifference_memLp
  have hu := memLp_norm_square_integrable C.U_difference_memLp
  have hv := memLp_norm_square_integrable C.V_difference_memLp
  have h := integral_mono hc ((hu.add hv).const_mul P.coordinateControl)
    (fun ω => P.coordinate_difference_sq_bound ω.1 ω.2)
  rw [integral_const_mul, integral_add' hu hv] at h
  exact h

theorem StarSupportCoupling.diagonalCoordinateError_le_ambient :
    C.diagonalCoordinateError ≤ D.coordinateControl * C.diagonalLabelError := by
  have hc := memLp_norm_square_integrable C.diagonalCoordinateDifference_memLp
  have hl := memLp_norm_square_integrable C.label_difference_memLp
  have h := integral_mono hc (hl.const_mul D.coordinateControl)
    (fun ω => D.coordinate_difference_sq_bound ω.1 ω.2)
  rw [integral_const_mul] at h
  exact h

theorem StarSupportCoupling.pairFirstCoordinateMoment_bound : C.pairFirstCoordinateMoment ≤ 2 * P.coordinateControl := by
  calc
    _ = ∫ x : Coordinates P.dim, ‖x‖ ^ 2 ∂P.law :=
      integral_comp_measurePreserving C.pair_fst_preserving
        (memLp_norm_square_integrable P.memLp_coordinates).aestronglyMeasurable
    _ ≤ _ := P.coordinate_secondMoment_bound P.law P.memLp_coordinates P.variance_U P.variance_V

theorem StarSupportCoupling.pairSecondCoordinateMoment_bound : C.pairSecondCoordinateMoment ≤ 2 * P.coordinateControl := by
  calc
    _ = ∫ x : Coordinates P.dim, ‖x‖ ^ 2 ∂C.target.pairMeasure :=
      integral_comp_measurePreserving C.pair_snd_preserving
        (memLp_norm_square_integrable C.target.pairCoordinates_memLp).aestronglyMeasurable
    _ ≤ _ := P.coordinate_secondMoment_bound C.target.pairMeasure C.target.pairCoordinates_memLp
      C.target.variance_U C.target.variance_V

def supportTransportErrorControl (P : PairLaw) (D : DiagonalLaw) : ℝ :=
  1 + P.coordinateControl + D.coordinateControl

def supportTransportMomentControl (P : PairLaw) : ℝ := 2 * (1 + 4 * P.coordinateControl)

theorem supportTransportErrorControl_pos (P : PairLaw) (D : DiagonalLaw) :
    0 < supportTransportErrorControl P D := by
  unfold supportTransportErrorControl
  linarith [P.coordinateControl_nonneg, D.coordinateControl_nonneg]

theorem supportTransportMomentControl_pos (P : PairLaw) : 0 < supportTransportMomentControl P := by
  unfold supportTransportMomentControl
  linarith [P.coordinateControl_nonneg]

theorem StarSupportCoupling.coordinateMomentFactor_le_support :
    C.coordinateMomentFactor ≤ supportTransportMomentControl P := by
  unfold coordinateMomentFactor supportTransportMomentControl
  linarith [C.pairFirstCoordinateMoment_bound, C.pairSecondCoordinateMoment_bound]

theorem StarSupportCoupling.totalCoordinateProductError_le_ambient :
    C.totalCoordinateProductError ≤ supportTransportErrorControl P D * (C.ambientPairError + C.diagonalLabelError) := by
  have hK1 : 1 ≤ supportTransportErrorControl P D := by
    unfold supportTransportErrorControl
    linarith [P.coordinateControl_nonneg, D.coordinateControl_nonneg]
  have hKp : P.coordinateControl ≤ supportTransportErrorControl P D := by
    unfold supportTransportErrorControl
    linarith [D.coordinateControl_nonneg]
  have hKd : D.coordinateControl ≤ supportTransportErrorControl P D := by
    unfold supportTransportErrorControl
    linarith [P.coordinateControl_nonneg]
  have hUV := mul_le_mul_of_nonneg_right hKp (add_nonneg C.UError_nonneg C.VError_nonneg)
  have hprod := mul_le_mul_of_nonneg_right hK1 C.pairProductError_nonneg
  have hdiag := mul_le_mul_of_nonneg_right hKd C.diagonalLabelError_nonneg
  have hp := C.pairCoordinateError_le_ambient
  have hd := C.diagonalCoordinateError_le_ambient
  unfold totalCoordinateProductError ambientPairError
  nlinarith

end EllipticLaw
