module

public import EllipticLaw.Appendix.BilinearIntegrability
public import EllipticLaw.Appendix.StarSupportFeatures

/-! # Appendix A.4: square integrability of local coupled differences -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw}

theorem StarSupportLaw.pairLocal_memLp (L : StarSupportLaw P D) (a : PairLocalCoefficients P) :
    MemLp (pairLocalFunction P a) 2 L.pairMeasure := by
  exact (L.pairCoordinates_memLp.continuousLinearMap_comp (coordinateFormLinearMap a.1).toContinuousLinearMap).add
    (L.centeredProduct_memLp.const_mul a.2)

theorem StarSupportLaw.diagonalLocal_memLp (L : StarSupportLaw P D) (a : Fin D.dim → ℂ) :
    MemLp (diagonalLocalFunction D a) 2 L.diagonalMeasure :=
  L.diagonalCoordinates_memLp.continuousLinearMap_comp (coordinateFormLinearMap a).toContinuousLinearMap

theorem StarSupportCoupling.pairLocalDifference_memLp (C : StarSupportCoupling P D) (a : PairLocalCoefficients P) :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => pairLocalFunction P a ω.1 - pairLocalFunction P a ω.2)
      2 C.pairCoupling := by
  have h1 := (pairLocalFunction_memLp P a).comp_measurePreserving C.pair_fst_preserving
  have h2 := (C.target.pairLocal_memLp a).comp_measurePreserving C.pair_snd_preserving
  simpa only [Function.comp_def, Pi.sub_apply] using! h1.sub h2

theorem StarSupportCoupling.diagonalLocalDifference_memLp (C : StarSupportCoupling P D) (a : Fin D.dim → ℂ) :
    MemLp (fun ω : Coordinates D.dim × Coordinates D.dim => diagonalLocalFunction D a ω.1 - diagonalLocalFunction D a ω.2)
      2 C.diagonalCoupling := by
  have h1 := (diagonalLocalFunction_memLp D a).comp_measurePreserving C.diagonal_fst_preserving
  have h2 := (C.target.diagonalLocal_memLp a).comp_measurePreserving C.diagonal_snd_preserving
  simpa only [Function.comp_def, Pi.sub_apply] using! h1.sub h2

theorem StarSupportCoupling.productDifference_memLp (C : StarSupportCoupling P D) :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2)
      2 C.pairCoupling := by
  have h1 := P.memLp_centeredProduct.comp_measurePreserving C.pair_fst_preserving
  have h2 := C.target.centeredProduct_memLp.comp_measurePreserving C.pair_snd_preserving
  have h : MemLp (fun ω : Coordinates P.dim × Coordinates P.dim =>
      (P.U ω.1 * P.V ω.1 - P.tau) - (P.U ω.2 * P.V ω.2 - P.tau)) 2 C.pairCoupling := h1.sub h2
  have he : (fun ω : Coordinates P.dim × Coordinates P.dim =>
      (P.U ω.1 * P.V ω.1 - P.tau) - (P.U ω.2 * P.V ω.2 - P.tau)) =
      (fun ω => P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2) := by
    funext ω
    ring
  rw [he] at h
  exact h

end EllipticLaw
