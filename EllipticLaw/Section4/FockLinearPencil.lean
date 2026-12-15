module

public import EllipticLaw.Section4.FockRootCouplings

/-! # A matrix-valued Fock linear pencil and all of its branch/root identities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def fockLinearPencil (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) : FockOperatorMatrix ι α :=
  scalarMatrixTensor D 1 + ∑ c, (scalarMatrixTensor (B c) (fockCreation c) +
    scalarMatrixTensor (B c).conjTranspose (ContinuousLinearMap.adjoint (fockCreation c)))

theorem fockLinearPencil_branch_cavity (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (a b : α) :
    star (fockMatrixRightBranch (ι := ι) a) * fockLinearPencil D B * fockMatrixRightBranch b =
      if a = b then fockLinearPencil D B else 0 := by
  simp only [fockLinearPencil, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [fockMatrix_branch_constant_cavity, fockMatrix_branch_creation_cavity,
    fockMatrix_branch_annihilation_cavity]
  by_cases hab : a = b <;> simp [hab]

theorem fockLinearPencil_root_corner (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) :
    (fockMatrixRootProjection : FockOperatorMatrix ι α) * fockLinearPencil D B * fockMatrixRootProjection =
      fockVacuumMatrixTensor D := by
  simp only [fockLinearPencil, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [fockMatrix_root_constant_corner, fockMatrix_root_creation_corner,
    fockMatrix_root_annihilation_corner, add_zero, zero_add, Finset.sum_const_zero]

theorem fockLinearPencil_root_branch (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (a : α) :
    fockMatrixRootProjection * fockLinearPencil D B * fockMatrixRightBranch a =
      fockVacuumMatrixTensor (B a).conjTranspose := by
  simp only [fockLinearPencil, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [fockMatrix_root_constant_branch, fockMatrix_root_creation_branch,
    fockMatrix_root_annihilation_branch, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem fockLinearPencil_star_formula (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) :
    star (fockLinearPencil D B) = fockLinearPencil D.conjTranspose B := by
  unfold fockLinearPencil
  rw [star_add (R := FockOperatorMatrix ι α), star_sum]
  simp only [star_add (R := FockOperatorMatrix ι α), scalarMatrixTensor_star,
    star_one, Matrix.conjTranspose_conjTranspose, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact add_comm _ _

theorem fockLinearPencil_star (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (hD : D.conjTranspose = D) : star (fockLinearPencil D B) = fockLinearPencil D B := by
  rw [fockLinearPencil_star_formula, hD]

theorem fockLinearPencil_branch_root (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (a : α) :
    star (fockMatrixRightBranch (ι := ι) a) * fockLinearPencil D B * fockMatrixRootProjection =
      fockVacuumMatrixTensor (B a) := by
  have h := congrArg star (fockLinearPencil_root_branch D.conjTranspose B a)
  simpa only [star_mul, fockLinearPencil_star_formula, fockMatrixRootProjection_star,
    fockVacuumMatrixTensor_star, Matrix.conjTranspose_conjTranspose, mul_assoc] using h

end EllipticLaw.Section4
