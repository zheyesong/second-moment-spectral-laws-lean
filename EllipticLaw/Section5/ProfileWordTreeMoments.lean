module

public import EllipticLaw.Section5.ProfileWordExpectationRecursion

/-! # Actual Fock profile words equal the finite marked-tree expansion -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_if_diagonal_apply (p : Prop) [Decidable p] (f : ι → ℂ) (i j : ι) :
    (if p then Matrix.diagonal f else (0 : Matrix ι ι ℂ)) i j =
      if p then Matrix.diagonal f i j else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]
    rfl

theorem profileStarWord_expectation_eq_treeMessage (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ)
    (W : List ProfileStarLetter) :
    fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) W) =
      Matrix.diagonal (profileWordTreeMessage S a W) := by
  have hAll : ∀ n : ℕ, ∀ W : List ProfileStarLetter, W.length = n →
      fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) W) =
        Matrix.diagonal (profileWordTreeMessage S a W) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hLen
      cases W with
      | nil =>
        rw [matrixWordProduct, fockMatrixExpectation_one]
        ext i j
        simp only [Matrix.one_apply, Matrix.diagonal_apply, profileWordTreeMessage_nil]
      | cons c W =>
        cases c with
        | diagonal b =>
          have hW : W.length < n := by simp only [List.length_cons] at hLen; omega
          rw [matrixWordProduct, profileStarWord_diagonal_expectation,
            ih W.length hW W rfl, Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          cases b with
          | false => exact (profileWordTreeMessage_diagonal S a W i).symm
          | true => exact (profileWordTreeMessage_diagonal_star S a W i).symm
        | circular b =>
          have hTake (k : Fin W.length) : (W.take k.val).length < n := by
            simp only [List.length_cons] at hLen
            simp only [List.length_take]
            omega
          have hDrop (k : Fin W.length) : (W.drop (k.val + 1)).length < n := by
            simp only [List.length_cons] at hLen
            simp only [List.length_drop]
            omega
          rw [matrixWordProduct, profileStarWord_circular_expectation S hS a b W]
          simp_rw [fun k => ih _ (hTake k) _ rfl, fun k => ih _ (hDrop k) _ rfl,
            circularProfileCovariance_symmetric S hSym]
          simp only [Matrix.diagonal_apply_eq]
          simp_rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst j
            simpa only [Matrix.sum_apply, matrix_if_diagonal_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply,
              Pi.mul_apply, treeMessageStep, treeWeightedMessage] using
              (profileWordTreeMessage_circular S a b W i).symm
          · simp only [Matrix.sum_apply, matrix_if_diagonal_apply, Matrix.diagonal_apply_ne _ hij,
              Matrix.zero_apply, ite_self, Finset.sum_const_zero]
  exact hAll W.length W rfl

end EllipticLaw.Section5
