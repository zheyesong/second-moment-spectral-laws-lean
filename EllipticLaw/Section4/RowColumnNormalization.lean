module

public import EllipticLaw.Section4.Rescaling

/-! # The explicit bounded-cost row and column normalization in Proposition 4.3 -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowVarianceSum (S : Profile ι) (i : ι) : ℝ := ∑ j, S i j

def columnVarianceSum (S : Profile ι) (j : ι) : ℝ := ∑ i, S i j

def rowLogReduction (S : Profile ι) (i : ι) : ℝ := Real.log (1 + rowVarianceSum S i)

def columnLogReduction (S : Profile ι) (j : ι) : ℝ := Real.log (1 + columnVarianceSum S j)

def rowNormalize (S : Profile ι) : Profile ι := rescaleProfile S (rowLogReduction S) 0

def columnNormalize (S : Profile ι) : Profile ι := rescaleProfile S 0 (columnLogReduction S)

def boundedNormalize (S : Profile ι) : Profile ι := columnNormalize (rowNormalize S)

theorem rowVarianceSum_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i : ι) :
    0 ≤ rowVarianceSum S i := Finset.sum_nonneg (fun j _ => hS i j)

theorem columnVarianceSum_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (j : ι) :
    0 ≤ columnVarianceSum S j := Finset.sum_nonneg (fun i _ => hS i j)

theorem rowLogReduction_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i : ι) :
    0 ≤ rowLogReduction S i := Real.log_nonneg (by linarith [rowVarianceSum_nonneg S hS i])

theorem columnLogReduction_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (j : ι) :
    0 ≤ columnLogReduction S j := Real.log_nonneg (by linarith [columnVarianceSum_nonneg S hS j])

theorem rowNormalize_apply (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i j : ι) :
    rowNormalize S i j = S i j / (1 + rowVarianceSum S i) := by
  have hp : 0 < 1 + rowVarianceSum S i := by linarith [rowVarianceSum_nonneg S hS i]
  simp only [rowNormalize, rescaleProfile, Pi.zero_apply, add_zero, rowLogReduction,
    Real.exp_neg, Real.exp_log hp, div_eq_mul_inv, mul_comm]

theorem columnNormalize_apply (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i j : ι) :
    columnNormalize S i j = S i j / (1 + columnVarianceSum S j) := by
  have hp : 0 < 1 + columnVarianceSum S j := by linarith [columnVarianceSum_nonneg S hS j]
  simp only [columnNormalize, rescaleProfile, Pi.zero_apply, zero_add, columnLogReduction,
    Real.exp_neg, Real.exp_log hp, div_eq_mul_inv, mul_comm]

theorem rowNormalize_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ rowNormalize S i j := rescaleProfile_nonneg S hS _ _

theorem columnNormalize_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ columnNormalize S i j := rescaleProfile_nonneg S hS _ _

theorem rowNormalize_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, rowNormalize S i j ≤ S i j :=
  rescaleProfile_le S hS _ _ (rowLogReduction_nonneg S hS) (fun _ => le_rfl)

theorem columnNormalize_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, columnNormalize S i j ≤ S i j :=
  rescaleProfile_le S hS _ _ (fun _ => le_rfl) (columnLogReduction_nonneg S hS)

theorem rowNormalize_row_sum_le_one (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i : ι) :
    rowVarianceSum (rowNormalize S) i ≤ 1 := by
  unfold rowVarianceSum
  simp_rw [rowNormalize_apply S hS]
  rw [← Finset.sum_div]
  apply (div_le_one (by linarith [rowVarianceSum_nonneg S hS i] : 0 < 1 + rowVarianceSum S i)).mpr
  change rowVarianceSum S i ≤ 1 + rowVarianceSum S i
  linarith

theorem columnNormalize_column_sum_le_one (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (j : ι) :
    columnVarianceSum (columnNormalize S) j ≤ 1 := by
  unfold columnVarianceSum
  simp_rw [columnNormalize_apply S hS]
  rw [← Finset.sum_div]
  apply (div_le_one (by linarith [columnVarianceSum_nonneg S hS j] : 0 < 1 + columnVarianceSum S j)).mpr
  change columnVarianceSum S j ≤ 1 + columnVarianceSum S j
  linarith

theorem boundedNormalize_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ boundedNormalize S i j := columnNormalize_nonneg _ (rowNormalize_nonneg S hS)

theorem boundedNormalize_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, boundedNormalize S i j ≤ S i j := fun i j =>
  (columnNormalize_le _ (rowNormalize_nonneg S hS) i j).trans (rowNormalize_le S hS i j)

theorem boundedNormalize_row_sum_le_one (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i : ι) :
    rowVarianceSum (boundedNormalize S) i ≤ 1 := by
  apply (Finset.sum_le_sum (fun j _ => columnNormalize_le _ (rowNormalize_nonneg S hS) i j)).trans
  exact rowNormalize_row_sum_le_one S hS i

theorem boundedNormalize_column_sum_le_one (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (j : ι) :
    columnVarianceSum (boundedNormalize S) j ≤ 1 :=
  columnNormalize_column_sum_le_one _ (rowNormalize_nonneg S hS) j

theorem boundedNormalize_eq_rescale (S : Profile ι) :
    boundedNormalize S = rescaleProfile S (rowLogReduction S) (columnLogReduction (rowNormalize S)) := by
  unfold boundedNormalize columnNormalize rowNormalize
  rw [rescaleProfile_comp]
  simp

theorem normalization_column_cost_le_dimension (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    (∑ j, columnLogReduction (rowNormalize S) j) ≤ (Fintype.card ι : ℝ) := by
  calc
    _ ≤ ∑ j, columnVarianceSum (rowNormalize S) j := by
      apply Finset.sum_le_sum
      intro j _
      have hp : 0 < 1 + columnVarianceSum (rowNormalize S) j := by
        linarith [columnVarianceSum_nonneg _ (rowNormalize_nonneg S hS) j]
      have hh := Real.log_le_sub_one_of_pos hp
      change Real.log (1 + columnVarianceSum (rowNormalize S) j) ≤ columnVarianceSum (rowNormalize S) j
      linarith
    _ = ∑ i, rowVarianceSum (rowNormalize S) i := Finset.sum_comm
    _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => rowNormalize_row_sum_le_one S hS i)
    _ = _ := by simp

theorem bounded_normalization_cost_bound [Nonempty ι] (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    rescalingCost (rowLogReduction S) (columnLogReduction (rowNormalize S)) ≤
      (∑ i, Real.log (1 + rowVarianceSum S i)) / Fintype.card ι + 1 := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hh := div_le_div_of_nonneg_right (normalization_column_cost_le_dimension S hS) hn.le
  unfold rescalingCost rescalingTotal
  rw [add_div]
  simpa only [div_self hn.ne', rowLogReduction, add_comm] using add_le_add_left hh
    ((∑ i, Real.log (1 + rowVarianceSum S i)) / Fintype.card ι)

end EllipticLaw.Section4
