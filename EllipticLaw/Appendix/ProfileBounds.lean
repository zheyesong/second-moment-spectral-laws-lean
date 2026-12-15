module

public import EllipticLaw.Basic

/-! # Appendix A.1--A.2: elementary variance-profile estimates -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι]

/-- The bounded-sum inequality used before the subset sampling argument in A.2. -/
theorem row_sum_sq_le {S : Profile ι} (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) (i : ι) : ∑ j, S i j ^ 2 ≤ ε := by
  calc
    ∑ j, S i j ^ 2 ≤ ∑ j, ε * S i j := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [hS.nonneg i j, hε i j]
    _ = ε := by rw [← Finset.mul_sum, hS.row_sum, mul_one]

theorem one_le_card_mul_entry_bound {S : Profile ι} (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) (i : ι) : 1 ≤ Fintype.card ι * ε := by
  calc
    1 = ∑ j, S i j := (hS.row_sum i).symm
    _ ≤ ∑ _j : ι, ε := Finset.sum_le_sum (fun j _ => hε i j)
    _ = Fintype.card ι * ε := by simp

variable [DecidableEq ι]

theorem matrix_pow_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (k : ℕ) (i j : ι) : 0 ≤ (S ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hS l j))

/-- Stochastic averaging preserves the largest-entry bound for every positive power. -/
theorem matrix_pow_entry_le {S : Profile ι} (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) {k : ℕ} (hk : 1 ≤ k) (i j : ι) :
    (S ^ k) i j ≤ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction k generalizing i j with
  | zero => simpa using hε i j
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    calc
      ∑ l, S i l * (S ^ (k + 1)) l j ≤ ∑ l, S i l * ε := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left (ih l j) (hS.nonneg i l)
      _ = ε := by rw [← Finset.sum_mul, hS.row_sum, one_mul]

/-- `Tr(S^k) ≤ N ε_N`, the short-cycle activity estimate in Appendix A.1. -/
theorem trace_pow_le {S : Profile ι} (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace (S ^ k) ≤ Fintype.card ι * ε := by
  calc
    Matrix.trace (S ^ k) ≤ ∑ _i : ι, ε :=
      Finset.sum_le_sum (fun i _ => matrix_pow_entry_le hS hε hk i i)
    _ = _ := by simp

end EllipticLaw
