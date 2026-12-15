module

public import EllipticLaw.Section4.EvenQuadrupleRows

/-! # The complementary half-edges form a permutation

Column counting proves bijectivity directly, without a decomposition of a
bipartite multigraph into alternating cycles.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def EvenPermutationQuadruple (p : Fin 4 → Equiv.Perm ι) : Prop :=
  ∀ i, EvenQuadrupleRow (fun r => p r i)

def rawQuadrupleComplement (p : Fin 4 → Equiv.Perm ι) (i : ι) : ι :=
  otherHalfRow (fun r => p r i)

theorem permutation_quadruple_column_count (p : Fin 4 → Equiv.Perm ι) (j : ι) :
    (∑ i, quadrupleMultiplicity (fun r => p r i) j) = 4 := by
  simp_rw [quadrupleMultiplicity_sum]
  rw [Finset.sum_comm]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

theorem rawQuadrupleComplement_fiber_card (p : Fin 4 → Equiv.Perm ι)
    (hp : EvenPermutationQuadruple p) (j : ι) :
    (Finset.univ.filter (fun i => rawQuadrupleComplement p i = j)).card = 1 := by
  let I := Finset.univ.filter (fun i => rawQuadrupleComplement p i = j)
  have hI : I.card = ∑ i, if rawQuadrupleComplement p i = j then 1 else 0 := by
    simp only [I, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hπ : (∑ i, if p 0 i = j then (1 : ℕ) else 0) = 1 := by
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  have he : (∑ i, quadrupleMultiplicity (fun r => p r i) j) = 2 + 2 * I.card := by
    calc
      _ = ∑ i, (2 * (if p 0 i = j then (1 : ℕ) else 0) +
          2 * (if rawQuadrupleComplement p i = j then 1 else 0)) :=
        Finset.sum_congr rfl (fun i _ => even_quadruple_row_half_count _ (hp i) j)
      _ = 2 * (∑ i, if p 0 i = j then (1 : ℕ) else 0) +
          2 * (∑ i, if rawQuadrupleComplement p i = j then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hπ, ← hI] <;> omega
  have hh := permutation_quadruple_column_count p j
  change I.card = 1
  omega

theorem bijective_of_fiber_card_one {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (h : ∀ b, (Finset.univ.filter (fun a => f a = b)).card = 1) :
    Function.Bijective f := by
  constructor
  · intro i j hij
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h (f i))
    have hi : i ∈ Finset.univ.filter (fun a => f a = f i) := by simp
    have hj : j ∈ Finset.univ.filter (fun a => f a = f i) := by simp [hij]
    rw [ha] at hi hj
    exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
  · intro b
    have hpos : 0 < (Finset.univ.filter (fun a => f a = b)).card := by rw [h b]; decide
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩

def quadrupleComplementPermutation (p : Fin 4 → Equiv.Perm ι) (hp : EvenPermutationQuadruple p) : Equiv.Perm ι :=
  Equiv.ofBijective (rawQuadrupleComplement p) (bijective_of_fiber_card_one _ (rawQuadrupleComplement_fiber_card p hp))

theorem quadrupleComplementPermutation_apply (p : Fin 4 → Equiv.Perm ι)
    (hp : EvenPermutationQuadruple p) (i : ι) :
    quadrupleComplementPermutation p hp i = rawQuadrupleComplement p i := rfl

theorem permutation_quadruple_value_choice (p : Fin 4 → Equiv.Perm ι)
    (hp : EvenPermutationQuadruple p) (r : Fin 4) (i : ι) :
    p r i = p 0 i ∨ p r i = quadrupleComplementPermutation p hp i :=
  even_quadruple_row_values (fun r => p r i) (hp i) r

end EllipticLaw.Section4
