module

public import EllipticLaw.Abstract.FreeCircularFamily
public import EllipticLaw.Abstract.CircularMarginalConvention
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! # Entry from an algebraic positive functional

Continuity is derived from positivity by mathlib's positive-map boundedness
theorem. The caller supplies a positive normalized linear functional, usual
freeness, and the fixed single-generator circular star law.
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {κ A : Type*} [DecidableEq κ] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def positiveLinearFunctionalCLM (τ : A →ₚ[ℂ] ℂ) : A →L[ℂ] ℂ :=
  τ.toLinearMap.mkContinuousOfExistsBound (by
    obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le τ
    exact ⟨C, hC⟩)

theorem positiveLinearFunctionalCLM_apply (τ : A →ₚ[ℂ] ℂ) (x : A) :
    positiveLinearFunctionalCLM τ x = τ x := rfl

theorem positiveLinearFunctional_continuous (τ : A →ₚ[ℂ] ℂ) : Continuous τ :=
  (positiveLinearFunctionalCLM τ).continuous

def positiveFreeCircularFamily (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (S : κ → Subalgebra ℂ A) (hFree : FreelyIndependentSubalgebras τ.toLinearMap S)
    (c : κ → A) (hc : ∀ k, c k ∈ S k) (hcstar : ∀ k, star (c k) ∈ S k)
    (hm : ∀ k, HasStandardCircularStarLaw (positiveLinearFunctionalCLM τ) (c k)) : FreeCircularFamily κ A where
  state := positiveLinearFunctionalCLM τ
  normalized := hτ
  algebras := S
  free := hFree
  generator := c
  mem := hc
  star_mem := hcstar
  circular_marginals := (circularMarginals_iff_standardStarLaws (positiveLinearFunctionalCLM τ) c).mpr hm

theorem positiveFreeCircularFamily_state (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (S : κ → Subalgebra ℂ A) (hFree : FreelyIndependentSubalgebras τ.toLinearMap S)
    (c : κ → A) (hc : ∀ k, c k ∈ S k) (hcstar : ∀ k, star (c k) ∈ S k)
    (hm : ∀ k, HasStandardCircularStarLaw (positiveLinearFunctionalCLM τ) (c k)) (x : A) :
    (positiveFreeCircularFamily τ hτ S hFree c hc hcstar hm).state x = τ x := rfl

end EllipticLaw.Abstract
