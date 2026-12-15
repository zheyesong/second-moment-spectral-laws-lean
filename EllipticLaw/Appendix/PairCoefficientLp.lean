module

public import EllipticLaw.Appendix.SinglePairVariance
public import EllipticLaw.Appendix.CoordinateLinearForms
public import EllipticLaw.Appendix.L2NormIdentity

/-! # Appendix A.3: inject the finite one-pair coefficient space into its actual L2 space -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev PairLocalCoefficients (P : PairLaw) := (Fin P.dim → ℂ) × ℂ

def pairLocalFunction (P : PairLaw) (a : PairLocalCoefficients P) (x : Coordinates P.dim) : ℂ :=
  coordinateLinearForm a.1 (fun i => x i) + a.2 * (P.U x * P.V x - P.tau)

theorem pairLocalFunction_memLp (P : PairLaw) (a : PairLocalCoefficients P) :
    MemLp (pairLocalFunction P a) 2 P.law := pairSingleBlock_memLp P (coordinateFormLinearMap a.1) a.2

theorem pairLocalFunction_add (P : PairLaw) (a b : PairLocalCoefficients P) :
    pairLocalFunction P (a + b) = pairLocalFunction P a + pairLocalFunction P b := by
  funext x
  simp only [pairLocalFunction, Prod.fst_add, Prod.snd_add, coordinateLinearForm, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]
  ring

theorem pairLocalFunction_smul (P : PairLaw) (c : ℂ) (a : PairLocalCoefficients P) :
    pairLocalFunction P (c • a) = c • pairLocalFunction P a := by
  funext x
  change (∑ i, (c * a.1 i) * (x i : ℂ)) + (c * a.2) *
      (P.U x * P.V x - P.tau) = c *
      ((∑ i, a.1 i * (x i : ℂ)) + a.2 * (P.U x * P.V x - P.tau))
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

def pairLocalLpMap (P : PairLaw) : PairLocalCoefficients P →ₗ[ℂ] Lp ℂ 2 P.law where
  toFun a := (pairLocalFunction_memLp P a).toLp (pairLocalFunction P a)
  map_add' a b := by
    rw [← MemLp.toLp_add (pairLocalFunction_memLp P a) (pairLocalFunction_memLp P b)]
    apply (MemLp.toLp_eq_toLp_iff (pairLocalFunction_memLp P (a + b))
      ((pairLocalFunction_memLp P a).add (pairLocalFunction_memLp P b))).mpr
    rw [pairLocalFunction_add]
  map_smul' c a := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (pairLocalFunction_memLp P a)]
    apply (MemLp.toLp_eq_toLp_iff (pairLocalFunction_memLp P (c • a))
      ((pairLocalFunction_memLp P a).const_smul c)).mpr
    rw [pairLocalFunction_smul]

theorem pairLocalLpMap_norm_sq (P : PairLaw) (a : PairLocalCoefficients P) :
    ‖pairLocalLpMap P a‖ ^ 2 = ∫ x, ‖pairLocalFunction P a x‖ ^ 2 ∂P.law :=
  norm_toLp_sq_eq_integral P.law (pairLocalFunction_memLp P a)

theorem pairLocalLpMap_injective (P : PairLaw) : Function.Injective (pairLocalLpMap P) := by
  have hk : ∀ a : PairLocalCoefficients P, pairLocalLpMap P a = 0 → a = 0 := by
    intro a ha
    by_contra hne
    have hcoeff : a.2 ≠ 0 ∨ coordinateFormLinearMap a.1 ≠ 0 := by
      by_cases hβ : a.2 = 0
      · right
        intro hL
        exact hne (Prod.ext ((coordinateFormLinearMap_eq_zero_iff a.1).mp hL) hβ)
      · exact Or.inl hβ
    have hpos : 0 < ∫ x, ‖pairLocalFunction P a x‖ ^ 2 ∂P.law :=
      pairSingleBlock_variance_pos P (coordinateFormLinearMap a.1) a.2 hcoeff
    have hn := pairLocalLpMap_norm_sq P a
    rw [ha, norm_zero, zero_pow two_ne_zero] at hn
    exact hpos.ne' hn.symm
  intro a b hab
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub, hab, sub_self]

end EllipticLaw
