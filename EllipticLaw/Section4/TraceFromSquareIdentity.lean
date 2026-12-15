module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Polarization converts equality of the two quadratic forms into traciality -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem tracial_of_star_mul_eq_mul_star (φ : A →ₗ[ℂ] ℂ)
    (hφ : ∀ X : A, φ (star X * X) = φ (X * star X)) (S T : A) : φ (S * T) = φ (T * S) := by
  have hAdd := hφ (star S + T)
  have hI := hφ (star S + Complex.I • T)
  have hS := hφ (star S)
  have hT := hφ T
  simp only [star_star] at hS
  simp only [star_add, star_star, mul_add, add_mul, map_add] at hAdd
  simp only [star_add, star_star, star_smul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, map_add, map_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_I] at hI
  rw [hS, hT] at hAdd hI
  linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hAdd - (Complex.I / 2) * hI
  simp [Complex.I_sq]

end EllipticLaw.Section4
