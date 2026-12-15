module

public import EllipticLaw.Section4.RowAffineForms
public import EllipticLaw.Section4.SecondMoment

/-! # The Section 4 phase polynomials are affine in every row -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rowEntry_isAffineRowForm (S : Profile ι) (a : ι → ℂ) (z : ℂ) (i j : ι) :
    IsAffineRowForm (rowEntry S a z i j) := by
  change IsAffineRowForm (fun y => (if j = i then z - a i else 0) - (Real.sqrt (S i j) : ℂ) * y j)
  simpa only [sub_eq_add_neg, neg_mul] using!
    coordinate_isAffineRowForm (if j = i then z - a i else 0) (-(Real.sqrt (S i j) : ℂ)) j

theorem permutationTerm_update_row (S : Profile ι) (a : ι → ℂ) (z : ℂ)
    (σ : Equiv.Perm ι) (r : ι) (x : SampleSpace ι) (y : ι → ℂ) :
    permutationTerm S a z σ (Function.update x r y) =
      (∏ i ∈ Finset.univ.erase r, rowEntry S a z i (σ i) (x i)) * rowEntry S a z r (σ r) y := by
  unfold permutationTerm
  rw [← Finset.prod_erase_mul Finset.univ _ (a := r) (Finset.mem_univ r), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem permutationTerm_isAffineInRows (S : Profile ι) (a : ι → ℂ) (z : ℂ) (σ : Equiv.Perm ι) :
    IsAffineInRows (permutationTerm S a z σ) := by
  intro r x
  have he : (fun y => permutationTerm S a z σ (Function.update x r y)) =
      (fun y => (∏ i ∈ Finset.univ.erase r, rowEntry S a z i (σ i) (x i)) * rowEntry S a z r (σ r) y) := by
    funext y
    exact permutationTerm_update_row S a z σ r x y
  rw [he]
  exact (rowEntry_isAffineRowForm S a z r (σ r)).const_mul _

theorem randomPolynomialValue_isAffineInRows (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) (z : ℂ) : IsAffineInRows (randomPolynomialValue w S a z) := by
  intro r x
  have he : (fun y => randomPolynomialValue w S a z (Function.update x r y)) =
      (fun y => ∑ σ, w.coeff σ * permutationTerm S a z σ (Function.update x r y)) := by
    funext y
    exact randomPolynomialValue_eq_sum w S a z _
  rw [he]
  exact IsAffineRowForm.sum _ (fun σ => (permutationTerm_isAffineInRows S a z σ r x).const_mul _)

theorem randomPolynomialValue_continuous (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) (z : ℂ) : Continuous (randomPolynomialValue w S a z) := by
  have he : randomPolynomialValue w S a z =
      fun x => ∑ σ, w.coeff σ * permutationTerm S a z σ x := by
    funext x
    exact randomPolynomialValue_eq_sum w S a z x
  rw [he]
  unfold permutationTerm rowEntry
  fun_prop

end EllipticLaw.Section4
