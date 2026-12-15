module

public import EllipticLaw.Section4.WeightedPairCycleBound
public import EllipticLaw.Section4.ReferenceSecondProfile

/-! # Positive row scaling preserves the actual weighted permutation pair -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem permutationWeight_row_scaling (A B : Profile ι) (r : ι → ℝ)
    (hScale : ∀ i j, B i j = r i * A i j) (σ : Equiv.Perm ι) :
    permutationWeight B σ = (∏ i, r i) * permutationWeight A σ := by
  simp only [permutationWeight, hScale, Finset.prod_mul_distrib]

theorem permanent_row_scaling (A B : Profile ι) (r : ι → ℝ)
    (hScale : ∀ i j, B i j = r i * A i j) :
    Matrix.permanent B = (∏ i, r i) * Matrix.permanent A := by
  calc
    _ = ∑ σ, permutationWeight B σ := (permutationWeight_total B).symm
    _ = (∏ i, r i) * ∑ σ, permutationWeight A σ := by
      simp_rw [permutationWeight_row_scaling A B r hScale]
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by congr 1; exact permutationWeight_total A

theorem gibbs_mass_row_scaling (A B : Profile ι) (r : ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hZA : 0 < Matrix.permanent A) (hZB : 0 < Matrix.permanent B)
    (hr : ∀ i, 0 < r i) (hScale : ∀ i j, B i j = r i * A i j) (σ : Equiv.Perm ι) :
    (permutationGibbsLaw B hB hZB).mass σ = (permutationGibbsLaw A hA hZA).mass σ := by
  rw [permutationGibbsLaw_mass, permutationGibbsLaw_mass,
    permutationWeight_row_scaling A B r hScale, permanent_row_scaling A B r hScale]
  have hp : (∏ i, r i) ≠ 0 := (Finset.prod_pos (fun i _ => hr i)).ne'
  field_simp [hp, hZA.ne']

theorem pairCycleExpectation_row_scaling (A B k : Profile ι) (r : ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hZA : 0 < Matrix.permanent A) (hZB : 0 < Matrix.permanent B)
    (hr : ∀ i, 0 < r i) (hScale : ∀ i j, B i j = r i * A i j) :
    pairCycleExpectation B hB hZB k = pairCycleExpectation A hA hZA k := by
  unfold pairCycleExpectation
  apply Finset.sum_congr rfl
  intro p _
  change ((permutationGibbsLaw B hB hZB).mass p.1 * (permutationGibbsLaw B hB hZB).mass p.2) *
      fullPairMultiplier k p =
    ((permutationGibbsLaw A hA hZA).mass p.1 * (permutationGibbsLaw A hA hZA).mass p.2) * fullPairMultiplier k p
  rw [gibbs_mass_row_scaling A B r hA hB hZA hZB hr hScale,
    gibbs_mass_row_scaling A B r hA hB hZA hZB hr hScale]

theorem referenceSecondProfile_row_scaling (S : Profile ι) (q : ι → ℝ) (M : ℝ) (i j : ι) :
    referenceSecondProfile S q M i j = (M + q i)⁻¹ * activityMatrix S q i j := by
  by_cases hij : i = j
  · subst j
    simp only [referenceSecondProfile, ite_true, activityMatrix, Matrix.add_apply,
      Matrix.diagonal_apply_eq, div_eq_mul_inv, mul_comm]
  · simp only [referenceSecondProfile, if_neg hij, add_zero, activityMatrix, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hij, div_eq_mul_inv, mul_comm]

end EllipticLaw.Section4
