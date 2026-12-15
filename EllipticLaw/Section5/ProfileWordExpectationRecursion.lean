module

public import EllipticLaw.Section5.ProfileWordOperators

/-! # Actual matrix vacuum recursions for the profile symbols -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profileSymbolContraction_covariance (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (b : Bool) (c : ProfileStarLetter) (X Y : Matrix ι ι ℂ) :
    (∑ e : ι × ι, circularProfileCoefficient S b e * X *
      profileSymbolContraction S (e, !b) c * Y) =
      if c = .circular (!b) then circularProfileCovariance S b X * Y else 0 := by
  cases c with
  | diagonal d => simp only [profileSymbolContraction, mul_zero, zero_mul, Finset.sum_const_zero,
      ProfileStarLetter.noConfusion, reduceCtorEq, ite_false]
  | circular d =>
    by_cases hd : (!b) = d
    · subst d
      simp only [profileSymbolContraction, ite_true]
      rw [← Finset.sum_mul, circularProfileCoefficient_covariance S hS b X]
    · have hne : ProfileStarLetter.circular d ≠ .circular (!b) := by
        intro h
        cases h
        exact hd rfl
      simp only [profileSymbolContraction, if_neg hd, mul_zero, zero_mul, Finset.sum_const_zero, if_neg hne]

theorem profileStarWord_diagonal_expectation (S : Profile ι) (a : ι → ℂ) (b : Bool)
    (W : List ProfileStarLetter) :
    fockMatrixExpectation (profileStarWordOperator S a (.diagonal b) *
      matrixWordProduct (profileStarWordOperator S a) W) =
      Matrix.diagonal (fun i => if b then star (a i) else a i) *
        fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) W) :=
  fockMatrixExpectation_constant_mul _ _

theorem profileStarWord_circular_expectation (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (b : Bool) (W : List ProfileStarLetter) :
    fockMatrixExpectation (profileStarWordOperator S a (.circular b) *
      matrixWordProduct (profileStarWordOperator S a) W) =
      ∑ k : Fin W.length, if W.get k = .circular (!b) then
        circularProfileCovariance S b (fockMatrixExpectation
          (matrixWordProduct (profileStarWordOperator S a) (W.take k.val))) *
          fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) (W.drop (k.val + 1))) else 0 := by
  have hTerm (e : ι × ι) :
      fockMatrixExpectation (scalarMatrixTensor (circularProfileCoefficient S b e) (fockLetter (e, b)) *
        matrixWordProduct (profileStarWordOperator S a) W) =
      ∑ k : Fin W.length, circularProfileCoefficient S b e *
        fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) (W.take k.val)) *
          profileSymbolContraction S (e, !b) (W.get k) *
            fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) (W.drop (k.val + 1))) := by
    exact fockMatrix_word_head_recursion (circularProfileCoefficient S b e) (e, b)
      (profileStarWordOperator S a) (profileSymbolContraction S (e, !b))
      (fun c => profileStarWordOperator_commutator S a (e, !b) c) W
  change fockMatrixExpectation ((∑ e : ι × ι,
      scalarMatrixTensor (circularProfileCoefficient S b e) (fockLetter (e, b))) *
        matrixWordProduct (profileStarWordOperator S a) W) = _
  rw [Finset.sum_mul, fockMatrixExpectation_sum]
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => profileSymbolContraction_covariance S hS b (W.get k) _ _)

theorem fockMatrixExpectation_one {κ : Type*} [DecidableEq κ] :
    fockMatrixExpectation (1 : FockOperatorMatrix ι (κ × Bool)) = 1 := by
  classical
  ext i j
  simp only [fockMatrixExpectation, CStarMatrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · simp only [if_pos hij, fockVacuumState_one]
  · simp only [if_neg hij, map_zero]

end EllipticLaw.Section5
