module

public import EllipticLaw.Section4.FourCoordinateProducts

/-! # A non-even four-factor row has an odd off-diagonal coordinate -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem non_even_row_has_off_diagonal_odd (v : Fin 4 → ι) (i : ι) (hv : ¬ EvenQuadrupleRow v) :
    ∃ j, j ≠ i ∧ ¬ Even (quadrupleMultiplicity v j) := by
  classical
  by_contra hn
  push Not at hn
  have hOther : Even (∑ j ∈ Finset.univ.erase i, quadrupleMultiplicity v j) :=
    Finset.even_sum (fun j => quadrupleMultiplicity v j) (fun j hj => hn j (Finset.ne_of_mem_erase hj))
  have hTotal : Even ((∑ j ∈ Finset.univ.erase i, quadrupleMultiplicity v j) + quadrupleMultiplicity v i) := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), sum_quadrupleMultiplicity]
    decide
  have hDiag := (Nat.even_add.mp hTotal).mp hOther
  apply hv
  intro j
  by_cases hji : j = i
  · simpa only [hji] using hDiag
  · exact hn j hji

theorem quadrupleMultiplicity_le_four (v : Fin 4 → ι) (j : ι) : quadrupleMultiplicity v j ≤ 4 := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

theorem odd_quadrupleMultiplicity_cases (v : Fin 4 → ι) (j : ι)
    (hj : ¬ Even (quadrupleMultiplicity v j)) :
    quadrupleMultiplicity v j = 1 ∨ quadrupleMultiplicity v j = 3 := by
  have hh := quadrupleMultiplicity_le_four v j
  simp only [Nat.even_iff] at hj
  omega

end EllipticLaw.Section4
