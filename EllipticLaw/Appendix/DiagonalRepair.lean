module

public import EllipticLaw.Basic

/-!
# Appendix A.2: the supported doubly stochastic trial matrix

This file constructs the trial matrix and its diagonal fill.
CoarsePermanentTheorem.lean later proves the supported capacity inequality used
by the pressure proof. The sharper finite Bethe inequality is an optional interface;
BetheEntropyCorrection.lean bounds the exact difference of the two functionals.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalCompletion (A : Profile ι) : Profile ι :=
  A + Matrix.diagonal (fun i => 1 - ∑ j, A i j)

/-- Fill a symmetric nonnegative matrix with zero diagonal up to row sum one. -/
theorem diagonalCompletion_stochastic {A : Profile ι}
    (hA : ∀ i j, 0 ≤ A i j) (hsym : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) :
    SymmetricStochastic (diagonalCompletion A) := by
  constructor
  · intro i j
    unfold diagonalCompletion
    rw [Matrix.add_apply]
    apply add_nonneg (hA i j)
    by_cases h : i = j
    · subst j
      simpa using sub_nonneg.mpr (hrow i)
    · simp [Matrix.diagonal_apply_ne _ h]
  · intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [diagonalCompletion, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h), hsym i j]
  · intro i
    simp [diagonalCompletion, Matrix.add_apply, Finset.sum_add_distrib,
      Matrix.diagonal_apply]

theorem diagonalCompletion_diag {A : Profile ι} (hdiag : ∀ i, A i i = 0) (i : ι) :
    diagonalCompletion A i i = 1 - ∑ j, A i j := by
  simp [diagonalCompletion, hdiag i]

/-- The total diagonal mass is exactly the lost off-diagonal row mass. -/
theorem diagonalCompletion_trace {A : Profile ι} (hdiag : ∀ i, A i i = 0) :
    Matrix.trace (diagonalCompletion A) = Fintype.card ι - ∑ i, ∑ j, A i j := by
  simp only [Matrix.trace, Matrix.diag, diagonalCompletion_diag hdiag,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Adding a strictly positive diagonal makes the completed matrix supported. -/
theorem diagonalCompletion_supported {A T : Profile ι}
    (hdiagT : ∀ i, T i i ≠ 0)
    (hsupport : ∀ i j, T i j = 0 → A i j = 0) :
    ∀ i j, T i j = 0 → diagonalCompletion A i j = 0 := by
  intro i j hij
  have hne : i ≠ j := by intro h; subst j; exact hdiagT i hij
  simp [diagonalCompletion, Matrix.add_apply, hsupport i j hij,
    Matrix.diagonal_apply_ne _ hne]

/-- Entries retained between good vertices, after dividing by `c`. -/
def trialOffDiagonal (S : Profile ι) (good : Finset ι) (c : ℝ) : Profile ι :=
  fun i j => if i ∈ good ∧ j ∈ good ∧ i ≠ j then S i j / c else 0

omit [Fintype ι] in
theorem trialOffDiagonal_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (good : Finset ι) {c : ℝ} (hc : 0 < c) (i j : ι) :
    0 ≤ trialOffDiagonal S good c i j := by
  unfold trialOffDiagonal
  split_ifs
  · exact div_nonneg (hS i j) hc.le
  · rfl

omit [Fintype ι] in
theorem trialOffDiagonal_symmetric {S : Profile ι} (hsym : ∀ i j, S i j = S j i)
    (good : Finset ι) (c : ℝ) (i j : ι) :
    trialOffDiagonal S good c i j = trialOffDiagonal S good c j i := by
  simp only [trialOffDiagonal, hsym i j, and_comm, and_left_comm, and_assoc, ne_comm]

omit [Fintype ι] in
@[simp] theorem trialOffDiagonal_diag (S : Profile ι) (good : Finset ι) (c : ℝ) (i : ι) :
    trialOffDiagonal S good c i i = 0 := by simp [trialOffDiagonal]

theorem trialOffDiagonal_row_le {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (good : Finset ι) {c : ℝ} (hc : 0 < c) (hrow : ∀ i, ∑ j, S i j ≤ c) (i : ι) :
    ∑ j, trialOffDiagonal S good c i j ≤ 1 := by
  calc
    ∑ j, trialOffDiagonal S good c i j ≤ ∑ j, S i j / c := by
      apply Finset.sum_le_sum
      intro j _
      unfold trialOffDiagonal
      split_ifs
      · rfl
      · exact div_nonneg (hS i j) hc.le
    _ = (∑ j, S i j) / c := (Finset.sum_div _ _ _).symm
    _ ≤ 1 := (div_le_one hc).mpr (hrow i)

end EllipticLaw
