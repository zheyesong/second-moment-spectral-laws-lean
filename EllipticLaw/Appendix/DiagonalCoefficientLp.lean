module

public import EllipticLaw.Appendix.LinearFormNondegeneracy

/-! # Appendix A.3: diagonal coefficient energy and the actual second moment -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def diagonalLocalFunction (D : DiagonalLaw) (a : Fin D.dim → ℂ) (x : Coordinates D.dim) : ℂ :=
  coordinateLinearForm a (fun i => x i)

theorem diagonalLocalFunction_memLp (D : DiagonalLaw) (a : Fin D.dim → ℂ) :
    MemLp (diagonalLocalFunction D a) 2 D.law := by
  simpa only [diagonalLocalFunction] using! D.coordinateForm_memLp a

theorem diagonalLocalFunction_add (D : DiagonalLaw) (a b : Fin D.dim → ℂ) :
    diagonalLocalFunction D (a + b) = diagonalLocalFunction D a + diagonalLocalFunction D b := by
  funext x
  simp [diagonalLocalFunction, coordinateLinearForm, add_mul, Finset.sum_add_distrib]

theorem diagonalLocalFunction_smul (D : DiagonalLaw) (c : ℂ) (a : Fin D.dim → ℂ) :
    diagonalLocalFunction D (c • a) = c • diagonalLocalFunction D a := by
  funext x
  simp [diagonalLocalFunction, coordinateLinearForm, Finset.mul_sum, mul_assoc]

def diagonalLocalLpMap (D : DiagonalLaw) : (Fin D.dim → ℂ) →ₗ[ℂ] Lp ℂ 2 D.law where
  toFun a := (diagonalLocalFunction_memLp D a).toLp (diagonalLocalFunction D a)
  map_add' a b := by
    rw [← MemLp.toLp_add (diagonalLocalFunction_memLp D a) (diagonalLocalFunction_memLp D b)]
    apply (MemLp.toLp_eq_toLp_iff (diagonalLocalFunction_memLp D (a + b))
      ((diagonalLocalFunction_memLp D a).add (diagonalLocalFunction_memLp D b))).mpr
    rw [diagonalLocalFunction_add]
  map_smul' c a := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (diagonalLocalFunction_memLp D a)]
    apply (MemLp.toLp_eq_toLp_iff (diagonalLocalFunction_memLp D (c • a))
      ((diagonalLocalFunction_memLp D a).const_smul c)).mpr
    rw [diagonalLocalFunction_smul]

theorem diagonalLocalLpMap_norm_sq (D : DiagonalLaw) (a : Fin D.dim → ℂ) :
    ‖diagonalLocalLpMap D a‖ ^ 2 = ∫ x, ‖diagonalLocalFunction D a x‖ ^ 2 ∂D.law :=
  norm_toLp_sq_eq_integral D.law (diagonalLocalFunction_memLp D a)

theorem diagonalLocalLpMap_injective (D : DiagonalLaw) : Function.Injective (diagonalLocalLpMap D) := by
  have hk : ∀ a : Fin D.dim → ℂ, diagonalLocalLpMap D a = 0 → a = 0 := by
    intro a ha
    have hz : (diagonalLocalFunction_memLp D a).toLp (diagonalLocalFunction D a) =
        (MemLp.zero : MemLp (0 : Coordinates D.dim → ℂ) 2 D.law).toLp 0 := by
      simpa only [MemLp.toLp_zero] using! ha
    exact D.coordinateForm_eq_zero_of_ae a ((MemLp.toLp_eq_toLp_iff (diagonalLocalFunction_memLp D a) MemLp.zero).mp hz)
  intro a b hab
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub, hab, sub_self]

theorem DiagonalLaw.coefficient_secondMoment_bounds (D : DiagonalLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin D.dim → ℂ,
      coefficientEnergy a ≤ C * (∫ x, ‖diagonalLocalFunction D a x‖ ^ 2 ∂D.law) ∧
      (∫ x, ‖diagonalLocalFunction D a x‖ ^ 2 ∂D.law) ≤ C * coefficientEnergy a := by
  obtain ⟨C, hC, hbounds⟩ := finiteCoefficient_injective_norm_sq_bounds
    (diagonalLocalLpMap D) (diagonalLocalLpMap_injective D)
  refine ⟨C, hC, fun a => ?_⟩
  simpa only [diagonalLocalLpMap_norm_sq] using hbounds a

theorem DiagonalLaw.linear_mean_zero (D : DiagonalLaw) (L : Coordinates D.dim →ₗ[ℝ] ℂ) :
    (∫ x, L x ∂D.law) = 0 := by
  have h := L.toContinuousLinearMap.integral_comp_comm (D.memLp_coordinates.integrable (by norm_num))
  rw [D.centered_coordinates, map_zero] at h
  exact h

end EllipticLaw
