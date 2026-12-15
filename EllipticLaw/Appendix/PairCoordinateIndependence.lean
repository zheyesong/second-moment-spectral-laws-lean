module

public import EllipticLaw.Appendix.PairCoefficientBounds

/-! # Appendix A.3: linear coordinate forms are independent under the support law -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.coordinateForm_memLp (P : PairLaw) (a : Fin P.dim → ℂ) :
    MemLp (fun x : Coordinates P.dim => coordinateLinearForm a (fun i => x i)) 2 P.law :=
  P.memLp_coordinates.continuousLinearMap_comp (coordinateFormLinearMap a).toContinuousLinearMap

theorem PairLaw.coordinateForm_eq_zero_of_ae (P : PairLaw) (a : Fin P.dim → ℂ)
    (ha : (fun x : Coordinates P.dim => coordinateLinearForm a (fun i => x i)) =ᵐ[P.law] 0) : a = 0 := by
  have hmap : pairLocalLpMap P (a, 0) = pairLocalLpMap P 0 := by
    apply (MemLp.toLp_eq_toLp_iff (pairLocalFunction_memLp P (a, 0))
      (pairLocalFunction_memLp P 0)).mpr
    filter_upwards [ha] with x hx
    simpa [pairLocalFunction, coordinateLinearForm] using hx
  exact congrArg Prod.fst (pairLocalLpMap_injective P hmap)

end EllipticLaw
