module

public import EllipticLaw.Appendix.CovariancePreservation

/-! # Appendix A.3: complex coefficient vectors as real-linear support functionals -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def coordinateFormLinearMap (a : Fin d → ℂ) : Coordinates d →ₗ[ℝ] ℂ where
  toFun x := coordinateLinearForm a (fun i => x i)
  map_add' x y := by
    simp [coordinateLinearForm, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [coordinateLinearForm, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Complex.ofReal_mul, Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem coordinateFormLinearMap_apply_basis (a : Fin d → ℂ) (i : Fin d) :
    coordinateFormLinearMap a ((EuclideanSpace.basisFun (Fin d) ℝ) i) = a i := by
  simp [coordinateFormLinearMap, coordinateLinearForm, EuclideanSpace.basisFun_apply, apply_ite]

theorem coordinateFormLinearMap_eq_zero_iff (a : Fin d → ℂ) : coordinateFormLinearMap a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have he := congrArg (fun L : Coordinates d →ₗ[ℝ] ℂ => L ((EuclideanSpace.basisFun (Fin d) ℝ) i)) h
    simpa only [coordinateFormLinearMap_apply_basis, LinearMap.zero_apply, Pi.zero_apply] using he
  · intro h
    subst a
    ext x
    simp [coordinateFormLinearMap, coordinateLinearForm]

end EllipticLaw
