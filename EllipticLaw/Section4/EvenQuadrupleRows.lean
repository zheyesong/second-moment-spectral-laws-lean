module

public import EllipticLaw.Section4.FiniteEntropy
public import Mathlib.Algebra.BigOperators.Fin

/-! # An even quadruple has two half-edges in each row -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [DecidableEq ι]

def quadrupleMultiplicity (v : Fin 4 → ι) (j : ι) : ℕ :=
  (Finset.univ.filter (fun r => v r = j)).card

def EvenQuadrupleRow (v : Fin 4 → ι) : Prop := ∀ j, Even (quadrupleMultiplicity v j)

def otherHalfRow (v : Fin 4 → ι) : ι := if v 1 = v 0 then v 2 else v 1

theorem quadrupleMultiplicity_sum (v : Fin 4 → ι) (j : ι) :
    quadrupleMultiplicity v j = ∑ r : Fin 4, if v r = j then 1 else 0 := by
  simp only [quadrupleMultiplicity, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem quadrupleMultiplicity_four (v : Fin 4 → ι) (j : ι) :
    quadrupleMultiplicity v j = (if v 0 = j then 1 else 0) + (if v 1 = j then 1 else 0) +
      (if v 2 = j then 1 else 0) + (if v 3 = j then 1 else 0) := by
  rw [quadrupleMultiplicity_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have he₁ : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  have he₂ : (0 : Fin 2).succ.succ = (2 : Fin 4) := by decide
  have he₃ : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := by decide
  rw [he₁, he₂, he₃]
  omega

theorem even_quadruple_row_pairings (v : Fin 4 → ι) (hv : EvenQuadrupleRow v) :
    (v 1 = v 0 ∧ v 3 = v 2) ∨ (v 2 = v 0 ∧ v 3 = v 1) ∨ (v 3 = v 0 ∧ v 2 = v 1) := by
  by_cases h₁ : v 1 = v 0
  · by_cases h₂ : v 2 = v 0
    · have h₃ : v 3 = v 0 := by
        by_contra hn
        have hh := hv (v 0)
        norm_num [quadrupleMultiplicity_four, h₁, h₂, hn] at hh
      exact Or.inl ⟨h₁, h₃.trans h₂.symm⟩
    · have h₃ : v 3 = v 2 := by
        by_contra hn
        have hh := hv (v 2)
        norm_num [quadrupleMultiplicity_four, h₁, h₂, Ne.symm h₂, hn] at hh
      exact Or.inl ⟨h₁, h₃⟩
  · by_cases h₂ : v 2 = v 0
    · have h₃ : v 3 = v 1 := by
        by_contra hn
        have hh := hv (v 1)
        norm_num [quadrupleMultiplicity_four, h₁, Ne.symm h₁, h₂, hn] at hh
      exact Or.inr (Or.inl ⟨h₂, h₃⟩)
    · have h₃ : v 3 = v 0 := by
        by_contra hn
        have hh := hv (v 0)
        norm_num [quadrupleMultiplicity_four, h₁, h₂, hn] at hh
      have h₂₁ : v 2 = v 1 := by
        by_contra hn
        have hh := hv (v 1)
        norm_num [quadrupleMultiplicity_four, h₁, Ne.symm h₁, h₃, hn] at hh
      exact Or.inr (Or.inr ⟨h₃, h₂₁⟩)

theorem even_quadruple_row_half_count (v : Fin 4 → ι) (hv : EvenQuadrupleRow v) (j : ι) :
    quadrupleMultiplicity v j = 2 * (if v 0 = j then 1 else 0) +
      2 * (if otherHalfRow v = j then 1 else 0) := by
  rw [quadrupleMultiplicity_four]
  obtain h | h | h := even_quadruple_row_pairings v hv
  · simp only [otherHalfRow, if_pos h.1, h.1, h.2, ite_true, ite_false]
    omega
  · by_cases h₁ : v 1 = v 0
    · simp only [otherHalfRow, if_pos h₁, h₁, h.1, h.2, ite_true, ite_false]
      omega
    · simp only [otherHalfRow, if_neg h₁, h.1, h.2, ite_true, ite_false]
      omega
  · by_cases h₁ : v 1 = v 0
    · simp only [otherHalfRow, if_pos h₁, h₁, h.1, h.2, ite_true, ite_false]
      omega
    · simp only [otherHalfRow, if_neg h₁, h.1, h.2, ite_true, ite_false]
      omega

theorem even_quadruple_row_values (v : Fin 4 → ι) (hv : EvenQuadrupleRow v) (r : Fin 4) :
    v r = v 0 ∨ v r = otherHalfRow v := by
  have hm : 0 < quadrupleMultiplicity v (v r) := by
    apply Finset.card_pos.mpr
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [even_quadruple_row_half_count v hv] at hm
  by_cases h₀ : v 0 = v r
  · exact Or.inl h₀.symm
  · by_cases ho : otherHalfRow v = v r
    · exact Or.inr ho.symm
    · simp only [h₀, ho, ite_false, mul_zero, add_zero, lt_self_iff_false] at hm

theorem even_quadruple_row_one_extra (v : Fin 4 → ι) (hv : EvenQuadrupleRow v)
    (hne : v 0 ≠ otherHalfRow v) : ∃! r : Fin 3, v r.succ = v 0 := by
  let I := Finset.univ.filter (fun r : Fin 3 => v r.succ = v 0)
  have hI : I.card = ∑ r : Fin 3, if v r.succ = v 0 then 1 else 0 := by
    simp only [I, Finset.card_eq_sum_ones, Finset.sum_filter]
  have he : quadrupleMultiplicity v (v 0) = 1 + I.card := by
    rw [quadrupleMultiplicity_sum, Fin.sum_univ_succ]
    simp only [if_pos rfl, ite_true]
    rw [hI]
  have hh := even_quadruple_row_half_count v hv (v 0)
  simp only [if_pos rfl, if_neg (Ne.symm hne), ite_true, mul_one, mul_zero, add_zero] at hh
  have hCard : I.card = 1 := by omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hCard
  have hPred : v r.succ = v 0 := by
    have hm : r ∈ I := by rw [hr]; simp
    exact (Finset.mem_filter.mp hm).2
  refine ⟨r, hPred, ?_⟩
  intro s hs
  have hm : s ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  rw [hr] at hm
  exact Finset.mem_singleton.mp hm

end EllipticLaw.Section4
