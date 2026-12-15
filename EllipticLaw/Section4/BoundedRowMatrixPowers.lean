module

public import EllipticLaw.Appendix.ProfileBounds

/-! # Matrix powers with a bounded row sum and a small largest entry -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_pow_entry_le_bounded_row (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ j, A i j ≤ M) (hentry : ∀ i j, A i j ≤ ε)
    (k : ℕ) (i j : ι) : (A ^ (k + 1)) i j ≤ ε * M ^ k := by
  induction k generalizing i j with
  | zero => simpa using hentry i j
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    calc
      _ ≤ ∑ a, A i a * (ε * M ^ k) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih a j) (hA i a))
      _ = (∑ a, A i a) * (ε * M ^ k) := (Finset.sum_mul _ _ _).symm
      _ ≤ M * (ε * M ^ k) :=
        mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg hε (pow_nonneg hM _))
      _ = ε * M ^ (k + 1) := by ring

theorem trace_pow_le_bounded_row (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ j, A i j ≤ M) (hentry : ∀ i j, A i j ≤ ε) (k : ℕ) :
    Matrix.trace (A ^ (k + 1)) ≤ Fintype.card ι * ε * M ^ k := by
  calc
    _ ≤ ∑ _ : ι, ε * M ^ k :=
      Finset.sum_le_sum (fun i _ => matrix_pow_entry_le_bounded_row A hA hM hε hrow hentry k i i)
    _ = _ := by simp; ring

theorem sum_two_powers_le (L : ℕ) : (∑ j ∈ Finset.range L, (2 : ℝ) ^ j) ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, pow_succ]; linarith

end EllipticLaw.Section4
