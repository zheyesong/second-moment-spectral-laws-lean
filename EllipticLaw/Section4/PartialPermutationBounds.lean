module

public import EllipticLaw.Section4.FiniteLawMaps

/-! # Specified-row probabilities for weighted permutations

Fixing rows can only decrease the unrestricted row-sum completion bound.
This provides the marked-component estimate without constructing minor
completion bijections.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def forcedRows (A : Profile ι) (I : Finset ι) (f : ι → ι) : Profile ι :=
  fun i j => if i ∈ I then if j = f i then A i j else 0 else A i j

theorem forcedRows_nonneg (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (I : Finset ι) (f : ι → ι) : ∀ i j, 0 ≤ forcedRows A I f i j := by
  intro i j
  unfold forcedRows
  split_ifs <;> first | exact hA i j | exact le_rfl

theorem permutationWeight_forcedRows (A : Profile ι) (I : Finset ι) (f : ι → ι)
    (σ : Equiv.Perm ι) :
    permutationWeight (forcedRows A I f) σ =
      if ∀ i ∈ I, σ i = f i then permutationWeight A σ else 0 := by
  classical
  by_cases h : ∀ i ∈ I, σ i = f i
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · simp [forcedRows, hi, h i hi]
    · simp [forcedRows, hi]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hif⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [forcedRows, hi, hif])

theorem forcedRows_row_sum (A : Profile ι) (I : Finset ι) (f : ι → ι) (i : ι) :
    (∑ j, forcedRows A I f i j) = if i ∈ I then A i (f i) else ∑ j, A i j := by
  by_cases hi : i ∈ I <;> simp [forcedRows, hi]

theorem forcedRows_permanent_bound (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) (I : Finset ι) (f : ι → ι) :
    Matrix.permanent (forcedRows A I f) ≤ ∏ i ∈ I, A i (f i) := by
  apply (permanent_le_product_row_sums _ (forcedRows_nonneg A hA I f)).trans
  calc
    _ ≤ ∏ i, if i ∈ I then A i (f i) else 1 := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun j _ => forcedRows_nonneg A hA I f i j)
      · intro i _
        rw [forcedRows_row_sum]
        split_ifs <;> first | exact le_rfl | exact hrow i
    _ = ∏ i ∈ I, A i (f i) := by rw [← Finset.prod_filter]; simp

theorem gibbs_specified_rows_probability (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) (I : Finset ι) (f : ι → ι) :
    (∑ σ, if ∀ i ∈ I, σ i = f i then (permutationGibbsLaw A hA hZ).mass σ else 0) =
      Matrix.permanent (forcedRows A I f) / Matrix.permanent A := by
  classical
  rw [← permutationWeight_total]
  simp only [weightTotal, permutationWeight_forcedRows, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp [permutationGibbsLaw_mass]

theorem gibbs_specified_rows_probability_bound (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) (hrow : ∀ i, ∑ j, A i j ≤ 1) (I : Finset ι) (f : ι → ι) :
    (∑ σ, if ∀ i ∈ I, σ i = f i then (permutationGibbsLaw A hA hZ).mass σ else 0) ≤
      (∏ i ∈ I, A i (f i)) / Matrix.permanent A := by
  rw [gibbs_specified_rows_probability]
  exact div_le_div_of_nonneg_right (forcedRows_permanent_bound A hA hrow I f) hZ.le

end EllipticLaw.Section4
