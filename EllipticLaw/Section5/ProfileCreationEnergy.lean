module

public import EllipticLaw.Section5.FockCreationSumNorm

/-! # Row and column sums are the two profile creation energies -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem circularProfileCoefficient_energy (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (b : Bool) :
    (∑ e : ι × ι, (circularProfileCoefficient S b e).conjTranspose *
      circularProfileCoefficient S b e) =
      Matrix.diagonal (fun i => if b then ∑ j, (S i j : ℂ) else ∑ j, (S j i : ℂ)) := by
  cases b with
  | false =>
    have h := circularProfileCoefficient_covariance S hS true (1 : Matrix ι ι ℂ)
    simpa only [circularProfileCoefficient, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true, Matrix.mul_one, circularProfileCovariance, Matrix.one_apply_eq, mul_one] using h
  | true =>
    have h := circularProfileCoefficient_covariance S hS false (1 : Matrix ι ι ℂ)
    simpa only [circularProfileCoefficient, Bool.not_false, Bool.false_eq_true, ite_false,
      ite_true, Matrix.conjTranspose_conjTranspose, Matrix.mul_one,
      circularProfileCovariance, Matrix.one_apply_eq, mul_one] using h

theorem profileStarWordOperator_creation_split (S : Profile ι) (a : ι → ℂ) :
    profileStarWordOperator S a (.circular false) =
      taggedCreationSum false (circularProfileCoefficient S false) +
        star (taggedCreationSum true (circularProfileCoefficient S true)) := by
  unfold profileStarWordOperator taggedCreationSum
  rw [star_sum (R := FockOperatorMatrix ι ((ι × ι) × Bool))]
  simp only [scalarMatrixTensor_star, circularProfileCoefficient, Bool.false_eq_true,
    ite_false, ite_true, Matrix.conjTranspose_conjTranspose,
    fockLetter, fockCircular, scalarMatrixTensor_add_right, Finset.sum_add_distrib,
    ContinuousLinearMap.star_eq_adjoint]

end EllipticLaw.Section5
