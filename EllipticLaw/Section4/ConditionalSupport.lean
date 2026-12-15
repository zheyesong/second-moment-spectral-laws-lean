module

public import EllipticLaw.Section4.RandomRevealRecord
public import EllipticLaw.Section4.PermutationMarginals

/-! # Conditioning and reveal posteriors preserve zero probabilities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

theorem FiniteLaw.condition_mass_eq_zero [DecidableEq β] (P : FiniteLaw α)
    (f : α → β) (b : β) (a : α) (ha : P.mass a = 0) : (P.condition f b).mass a = 0 := by
  by_cases hb : (P.map f).mass b = 0
  · rw [P.condition_of_zero f b hb]
    exact ha
  · rw [P.condition_mass_of_pos f b (lt_of_le_of_ne ((P.map f).nonneg b) (Ne.symm hb))]
    simp only [ha, ite_self, zero_div]

theorem FiniteLaw.map_mass_eq_zero_of_support [DecidableEq β]
    (P Q : FiniteLaw α) (f : α → β) (b : β)
    (hPQ : ∀ a, P.mass a = 0 → Q.mass a = 0) (hb : (P.map f).mass b = 0) :
    (Q.map f).mass b = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : f a = b
  · rw [if_pos h, hPQ a (P.mass_eq_zero_of_map_mass_eq_zero f hb h)]
  · rw [if_neg h]

theorem revealHistoryPosterior_mass_eq_zero [Nonempty ι] (P : FiniteLaw α)
    (bits : ι → α → Bool) (n : ℕ) (h : RevealHistory ι n) (a : α) (ha : P.mass a = 0) :
    (revealHistoryPosterior P bits n h).mass a = 0 := by
  induction n generalizing P with
  | zero => exact ha
  | succ n ih =>
      exact ih _ h.2 (P.condition_mass_eq_zero (bits h.1.1) h.1.2 a ha)

theorem randomRevealPosterior_map_mass_eq_zero [Nonempty ι] [DecidableEq β]
    (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (r : RandomRevealRecord ι m)
    (f : α → β) (b : β) (hb : (P.map f).mass b = 0) :
    ((randomRevealPosterior P bits m r).map f).mass b = 0 := by
  exact P.map_mass_eq_zero_of_support _ f b
    (fun a ha => revealHistoryPosterior_mass_eq_zero P bits r.1.val r.2 a ha) hb

theorem randomRevealPosterior_gibbs_edge_zero [Nonempty ι] [DecidableEq ι]
    (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hZ : 0 < Matrix.permanent A)
    (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (r : RandomRevealRecord ι m)
    (i j : ι) (hij : A i j = 0) :
    edgeMarginal (randomRevealPosterior (permutationGibbsLaw A hA hZ) bits m r) i j = 0 := by
  have hh := randomRevealPosterior_map_mass_eq_zero (permutationGibbsLaw A hA hZ) bits m r
    (fun σ => σ i) j (permutationGibbsLaw_edge_zero A hA hZ i j hij)
  exact hh

end EllipticLaw.Section4
