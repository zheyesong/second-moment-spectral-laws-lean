module

public import EllipticLaw.Abstract.WordPolynomialAlgebra
public import Mathlib.Data.List.OfFn

/-! # The ordinary centered-alternating definition of free subalgebras

This definition concerns arbitrary elements of the unital subalgebras, not just
the designated generators or individual letters in their star words.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

def FreelyIndependentSubalgebras (φ : A →ₗ[ℂ] ℂ) (S : κ → Subalgebra ℂ A) : Prop :=
  ∀ n : ℕ, ∀ i : Fin (n + 1) → κ, ∀ x : Fin (n + 1) → A,
    (∀ k : Fin n, i k.castSucc ≠ i k.succ) →
    (∀ k, x k ∈ S (i k)) → (∀ k, φ (x k) = 0) → φ (List.ofFn x).prod = 0

theorem freelyIndependentSubalgebras_mono (φ : A →ₗ[ℂ] ℂ) (S T : κ → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ T) (hST : ∀ k, S k ≤ T k) :
    FreelyIndependentSubalgebras φ S := by
  intro n i x hAlt hMem hZero
  exact hFree n i x hAlt (fun k => hST (i k) (hMem k)) hZero

theorem freelyIndependentSubalgebras_map (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (S : κ → Subalgebra ℂ A) (f : A →ₐ[ℂ] B)
    (hState : ∀ x, ψ (f x) = φ x) (hFree : FreelyIndependentSubalgebras φ S) :
    FreelyIndependentSubalgebras ψ (fun k => (S k).map f) := by
  intro n i x hAlt hMem hZero
  have hLift (k : Fin (n + 1)) : ∃ a : A, a ∈ S (i k) ∧ f a = x k := hMem k
  choose a ha hfa using hLift
  have hCenter (k : Fin (n + 1)) : φ (a k) = 0 := by rw [← hState, hfa]; exact hZero k
  have hMoment := hFree n i a hAlt ha hCenter
  have hProd : (List.ofFn x).prod = f (List.ofFn a).prod := by
    rw [map_list_prod]
    have hList : List.ofFn x = (List.ofFn a).map f := by
      rw [← List.ofFn_comp']
      congr 1
      funext k
      exact (hfa k).symm
    rw [hList]
  rw [hProd, hState, hMoment]

theorem freelyIndependentSubalgebras_comap (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (T : κ → Subalgebra ℂ B) (f : A →ₐ[ℂ] B)
    (hState : ∀ x, ψ (f x) = φ x) (hFree : FreelyIndependentSubalgebras ψ T) :
    FreelyIndependentSubalgebras φ (fun k => (T k).comap f) := by
  intro n i x hAlt hMem hZero
  have hMoment := hFree n i (fun k => f (x k)) hAlt hMem (fun k => by rw [hState, hZero k])
  rw [List.ofFn_comp', ← map_list_prod, hState] at hMoment
  exact hMoment

end EllipticLaw.Abstract
