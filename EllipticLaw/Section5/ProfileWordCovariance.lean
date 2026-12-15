module

public import EllipticLaw.Section5.FockMatrixCoefficientWords
public import EllipticLaw.Section4.HermitizedProfileCovariance

/-! # The literal circular-profile covariance in matrix-word contractions -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def circularProfileCoefficient (S : Profile ι) (b : Bool) (e : ι × ι) : Matrix ι ι ℂ :=
  if b then (Matrix.single e.1 e.2 (Real.sqrt (S e.1 e.2) : ℂ)).conjTranspose
    else Matrix.single e.1 e.2 (Real.sqrt (S e.1 e.2) : ℂ)

def circularProfileCovariance (S : Profile ι) (b : Bool) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => if b then ∑ j, (S j i : ℂ) * X j j else ∑ j, (S i j : ℂ) * X j j)

theorem circularProfileCoefficient_flip (S : Profile ι) (b : Bool) (e : ι × ι) :
    circularProfileCoefficient S (!b) e = (circularProfileCoefficient S b e).conjTranspose := by
  cases b <;> simp only [circularProfileCoefficient, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true, Matrix.conjTranspose_conjTranspose]

theorem circularProfileCoefficient_covariance (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (b : Bool) (X : Matrix ι ι ℂ) :
    (∑ e : ι × ι, circularProfileCoefficient S b e * X * circularProfileCoefficient S (!b) e) =
      circularProfileCovariance S b X := by
  cases b with
  | false =>
    simp only [circularProfileCoefficient, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    have hTerm (e : ι × ι) := single_sqrt_covariance X e.1 e.2 (hS e.1 e.2)
    simp_rw [hTerm]
    ext i j
    simp [circularProfileCovariance, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.single_apply, Matrix.diagonal_apply, ite_and, eq_comm]
  | true =>
    simp only [circularProfileCoefficient, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    have hTerm (e : ι × ι) :
        (Matrix.single e.1 e.2 (Real.sqrt (S e.1 e.2) : ℂ)).conjTranspose * X *
          Matrix.single e.1 e.2 (Real.sqrt (S e.1 e.2) : ℂ) =
        Matrix.single e.2 e.2 ((S e.1 e.2 : ℂ) * X e.1 e.1) := by
      simpa only [Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal] using
        (single_sqrt_covariance X e.2 e.1 (hS e.1 e.2))
    simp_rw [hTerm]
    ext i j
    simp [circularProfileCovariance, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.single_apply, Matrix.diagonal_apply, ite_and, eq_comm]

theorem circularProfileCovariance_symmetric (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (b : Bool) (X : Matrix ι ι ℂ) :
    circularProfileCovariance S b X = Matrix.diagonal (fun i => ∑ j, (S i j : ℂ) * X j j) := by
  cases b with
  | false => rfl
  | true =>
    change Matrix.diagonal (fun i => ∑ j, (S j i : ℂ) * X j j) = _
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym j i]

end EllipticLaw.Section5
