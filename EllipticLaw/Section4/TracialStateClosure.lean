module

public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Extending generator-wise cyclicity to a closed star algebra -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- A star-compatible linear functional that moves generators around every
polynomial is tracial on the generated star algebra. -/
theorem tracial_on_star_adjoin (τ : A →L[ℂ] ℂ) (hStar : ∀ x, τ (star x) = star (τ x))
    (s : Set A)
    (hGen : ∀ x ∈ s, ∀ y ∈ StarAlgebra.adjoin ℂ s, τ (y * x) = τ (x * y)) :
    ∀ x ∈ StarAlgebra.adjoin ℂ s, ∀ y ∈ StarAlgebra.adjoin ℂ s, τ (y * x) = τ (x * y) := by
  intro x hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact hGen x hx
  | algebraMap c =>
    intro y _
    exact congrArg τ (Algebra.commutes c y).symm
  | add x y hx hy ihx ihy =>
    intro z hz
    rw [mul_add, add_mul, map_add, map_add, ihx z hz, ihy z hz]
  | mul x y hx hy ihx ihy =>
    intro z hz
    calc
      τ (z * (x * y)) = τ ((z * x) * y) := by rw [mul_assoc]
      _ = τ (y * (z * x)) := ihy _ ((StarAlgebra.adjoin ℂ s).mul_mem hz hx)
      _ = τ ((y * z) * x) := by rw [mul_assoc]
      _ = τ (x * (y * z)) := ihx _ ((StarAlgebra.adjoin ℂ s).mul_mem hy hz)
      _ = τ ((x * y) * z) := by rw [mul_assoc]
  | star x hx ihx =>
    intro z hz
    have h := congrArg star (ihx (star z) (star_mem hz))
    rw [← hStar, ← hStar, star_mul, star_mul, star_star] at h
    exact h.symm

/-- Continuity extends a trace identity from a star algebra to its norm closure. -/
theorem tracial_on_star_closure [ContinuousStar A] (τ : A →L[ℂ] ℂ) (S : StarSubalgebra ℂ A)
    (hTrace : ∀ x ∈ S, ∀ y ∈ S, τ (x * y) = τ (y * x)) :
    ∀ x ∈ S.topologicalClosure, ∀ y ∈ S.topologicalClosure, τ (x * y) = τ (y * x) := by
  intro x hx y hy
  change x ∈ closure (S : Set A) at hx
  change y ∈ closure (S : Set A) at hy
  have hInner : ∀ a ∈ S, τ (a * y) = τ (y * a) := by
    intro a ha
    have hClosed : IsClosed {b : A | τ (a * b) = τ (b * a)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact (hClosed.closure_subset_iff.mpr (fun b hb => hTrace a ha b hb)) hy
  have hClosed : IsClosed {a : A | τ (a * y) = τ (y * a)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact (hClosed.closure_subset_iff.mpr hInner) hx

end EllipticLaw.Section4
