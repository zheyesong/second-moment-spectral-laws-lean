module

public import EllipticLaw.Appendix.BilinearPairFunctions
public import EllipticLaw.Appendix.FiniteCoefficientBounds

/-! # Appendix A.3: actual second-moment bounds for one cross-block matrix -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev CrossCoefficients (P Q : PairLaw) := Fin P.dim × Fin Q.dim → ℂ

def crossLocalFunction (P Q : PairLaw) (a : CrossCoefficients P Q)
    (ω : Coordinates P.dim × Coordinates Q.dim) : ℂ :=
  coordinateBilinearForm (fun i k => a (i, k)) ω.1 ω.2

theorem crossLocalFunction_memLp (P Q : PairLaw) (a : CrossCoefficients P Q) :
    MemLp (crossLocalFunction P Q a) 2 (P.law.prod Q.law) :=
  coordinateBilinearForm_memLp P Q (fun i k => a (i, k))

theorem crossLocalFunction_add (P Q : PairLaw) (a b : CrossCoefficients P Q) :
    crossLocalFunction P Q (a + b) = crossLocalFunction P Q a + crossLocalFunction P Q b := by
  funext ω
  simp [crossLocalFunction, coordinateBilinearForm, add_mul, Finset.sum_add_distrib]

theorem crossLocalFunction_smul (P Q : PairLaw) (c : ℂ) (a : CrossCoefficients P Q) :
    crossLocalFunction P Q (c • a) = c • crossLocalFunction P Q a := by
  funext ω
  simp [crossLocalFunction, coordinateBilinearForm, Finset.mul_sum, mul_assoc]

def crossLocalLpMap (P Q : PairLaw) : CrossCoefficients P Q →ₗ[ℂ] Lp ℂ 2 (P.law.prod Q.law) where
  toFun a := (crossLocalFunction_memLp P Q a).toLp (crossLocalFunction P Q a)
  map_add' a b := by
    rw [← MemLp.toLp_add (crossLocalFunction_memLp P Q a) (crossLocalFunction_memLp P Q b)]
    apply (MemLp.toLp_eq_toLp_iff (crossLocalFunction_memLp P Q (a + b))
      ((crossLocalFunction_memLp P Q a).add (crossLocalFunction_memLp P Q b))).mpr
    rw [crossLocalFunction_add]
  map_smul' c a := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (crossLocalFunction_memLp P Q a)]
    apply (MemLp.toLp_eq_toLp_iff (crossLocalFunction_memLp P Q (c • a))
      ((crossLocalFunction_memLp P Q a).const_smul c)).mpr
    rw [crossLocalFunction_smul]

theorem crossLocalLpMap_norm_sq (P Q : PairLaw) (a : CrossCoefficients P Q) :
    ‖crossLocalLpMap P Q a‖ ^ 2 = ∫ ω, ‖crossLocalFunction P Q a ω‖ ^ 2 ∂P.law.prod Q.law :=
  norm_toLp_sq_eq_integral (P.law.prod Q.law) (crossLocalFunction_memLp P Q a)

theorem crossLocalLpMap_injective (P Q : PairLaw) : Function.Injective (crossLocalLpMap P Q) := by
  have hk : ∀ a : CrossCoefficients P Q, crossLocalLpMap P Q a = 0 → a = 0 := by
    intro a ha
    have hz : (crossLocalFunction_memLp P Q a).toLp (crossLocalFunction P Q a) =
        (MemLp.zero : MemLp (0 : Coordinates P.dim × Coordinates Q.dim → ℂ) 2
          (P.law.prod Q.law)).toLp 0 := by
      simpa only [MemLp.toLp_zero] using! ha
    have hae := (MemLp.toLp_eq_toLp_iff (crossLocalFunction_memLp P Q a) MemLp.zero).mp hz
    have hc := coordinateBilinearForm_eq_zero_of_ae P Q (fun i k => a (i, k)) hae
    funext ik
    exact congrFun (congrFun hc ik.1) ik.2
  intro a b hab
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub, hab, sub_self]

theorem PairLaw.crossCoefficient_secondMoment_bounds (P Q : PairLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : CrossCoefficients P Q,
      coefficientEnergy a ≤ C * (∫ ω, ‖crossLocalFunction P Q a ω‖ ^ 2 ∂P.law.prod Q.law) ∧
      (∫ ω, ‖crossLocalFunction P Q a ω‖ ^ 2 ∂P.law.prod Q.law) ≤ C * coefficientEnergy a := by
  obtain ⟨C, hC, hbounds⟩ := finiteCoefficient_injective_norm_sq_bounds
    (crossLocalLpMap P Q) (crossLocalLpMap_injective P Q)
  refine ⟨C, hC, fun a => ?_⟩
  simpa only [crossLocalLpMap_norm_sq] using hbounds a

end EllipticLaw
