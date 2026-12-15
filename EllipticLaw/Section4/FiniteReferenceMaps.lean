module

public import EllipticLaw.Section4.FiniteRelativeEntropy

/-! # Entropy bounded by an actual reference law after an injective observation -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem FiniteLaw.entropy_le_reference_map (P : FiniteLaw α) (Q : FiniteLaw β) (f : α → β)
    (hf : Function.Injective f) (hsupport : ∀ a, P.mass a ≠ 0 → Q.mass (f a) ≠ 0) :
    P.entropy ≤ -∑ a, P.mass a * Real.log (Q.mass (f a)) := by
  have hs : ∀ b, Q.mass b = 0 → (P.map f).mass b = 0 := by
    intro b hb
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : f a = b
    · rw [if_pos ha]
      by_contra hp
      exact hsupport a hp (ha ▸ hb)
    · rw [if_neg ha]
  have hh := (P.map f).entropy_le_crossEntropy Q hs
  rw [P.entropy_map_of_injective f hf, P.map_expect f (fun b => Real.log (Q.mass b))] at hh
  exact hh

end EllipticLaw.Section4
