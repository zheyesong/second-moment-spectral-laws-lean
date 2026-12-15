module

public import EllipticLaw.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! # Hermitian resolvents in the Euclidean operator norm

The continuous functional calculus gives the dimension-free upper-half-plane
bound needed for the remaining Hermitized trace limit.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitianResolvent (H : Matrix ι ι ℂ) (ξ : ℂ) : Matrix ι ι ℂ :=
  (H-ξ • 1)⁻¹

theorem hermitian_shift_isUnit (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : IsUnit (H-ξ • 1) := by
  have hnot : ξ ∉ spectrum ℂ H := by
    intro h
    exact hξ (hH.isSelfAdjoint.im_eq_zero_of_mem_spectrum h)
  have hu : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) ξ-H) := by
    simpa only [spectrum,resolventSet,Set.mem_compl_iff,Set.mem_setOf_eq,not_not] using hnot
  have hh := hu.neg
  simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using hh

theorem hermitian_shift_det_ne_zero (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : (H-ξ • 1).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hermitian_shift_isUnit H hH hξ))

theorem hermitianResolvent_mul (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : hermitianResolvent H ξ*(H-ξ • 1) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hermitian_shift_det_ne_zero H hH hξ))

theorem mul_hermitianResolvent (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : (H-ξ • 1)*hermitianResolvent H ξ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hermitian_shift_det_ne_zero H hH hξ))

theorem hermitianResolvent_eq_cfc (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    hermitianResolvent H ξ = cfc (fun x : ℂ => (x-ξ)⁻¹) H := by
  have hnormal : IsStarNormal H := hH.isSelfAdjoint.isStarNormal
  have hn : ∀ x ∈ spectrum ℂ H, x-ξ ≠ 0 := by
    intro x hx he
    have heq := sub_eq_zero.mp he
    exact hξ (heq ▸ hH.isSelfAdjoint.im_eq_zero_of_mem_spectrum hx)
  have hf : cfc (fun x : ℂ => x-ξ) H = H-ξ • 1 := by
    have hh := cfc_sub id (fun _ : ℂ => ξ) H
    rw [cfc_id ℂ H hnormal,cfc_const ξ H hnormal,Algebra.algebraMap_eq_smul_one] at hh
    simpa only [id_eq] using hh
  rw [cfc_inv (fun x : ℂ => x-ξ) H hn (by fun_prop) hnormal,hf,
    ← Matrix.nonsing_inv_eq_ringInverse]
  rfl

theorem hermitianResolvent_norm_le (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) : ‖hermitianResolvent H ξ‖ ≤ 1/ξ.im := by
  rw [hermitianResolvent_eq_cfc H hH hξ.ne']
  apply norm_cfc_le (by positivity)
  intro x hx
  have him : (x-ξ).im = -ξ.im := by rw [Complex.sub_im,hH.isSelfAdjoint.im_eq_zero_of_mem_spectrum hx]; ring
  have hnorm : ξ.im ≤ ‖x-ξ‖ := by
    have hh := Complex.abs_im_le_norm (x-ξ)
    rw [him,abs_neg,abs_of_pos hξ] at hh
    exact hh
  rw [norm_inv,one_div]
  exact inv_anti₀ hξ hnorm

theorem hermitianResolvent_conjTranspose (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ξ : ℂ) :
    (hermitianResolvent H ξ)ᴴ = hermitianResolvent H (conj ξ) := by
  unfold hermitianResolvent
  rw [Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hH.eq]
  rfl

theorem hermitianResolvent_identity (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ ζ : ℂ} (hξ : ξ.im ≠ 0) (hζ : ζ.im ≠ 0) :
    hermitianResolvent H ξ-hermitianResolvent H ζ =
      (ξ-ζ) • (hermitianResolvent H ξ*hermitianResolvent H ζ) := by
  let R := hermitianResolvent H ξ
  let T := hermitianResolvent H ζ
  have hR := hermitianResolvent_mul H hH hξ
  have hT := mul_hermitianResolvent H hH hζ
  have he : R*((H-ζ • 1)-(H-ξ • 1))*T = R-T := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hT,Matrix.mul_one,
      hR,Matrix.one_mul]
  have hd : (H-ζ • 1)-(H-ξ • 1) = (ξ-ζ) • (1 : Matrix ι ι ℂ) := by module
  rw [hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at he
  exact he.symm

theorem hermitianResolvent_lipschitz_bound (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ ζ : ℂ} (hξ : 0 < ξ.im) (hζ : 0 < ζ.im) :
    ‖hermitianResolvent H ξ-hermitianResolvent H ζ‖ ≤ ‖ξ-ζ‖/(ξ.im*ζ.im) := by
  rw [hermitianResolvent_identity H hH hξ.ne' hζ.ne',norm_smul]
  have hh := (norm_mul_le _ _).trans (mul_le_mul
    (hermitianResolvent_norm_le H hH hξ) (hermitianResolvent_norm_le H hH hζ)
    (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)

end EllipticLaw
