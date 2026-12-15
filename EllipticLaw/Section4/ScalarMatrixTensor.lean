module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! # Scalar matrices tensored with one operator

These exact finite algebra identities support the vacuum-corner Schur argument.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

def scalarMatrixTensor (M : Matrix ι ι ℂ) (a : A) : CStarMatrix ι ι A :=
  CStarMatrix.ofMatrix (fun i j => M i j • a)

theorem scalarMatrixTensor_apply (M : Matrix ι ι ℂ) (a : A) (i j : ι) :
    scalarMatrixTensor M a i j = M i j • a := rfl

theorem scalarMatrixTensor_add_left (M N : Matrix ι ι ℂ) (a : A) :
    scalarMatrixTensor (M + N) a = scalarMatrixTensor M a + scalarMatrixTensor N a := by
  ext i j
  exact add_smul (M i j) (N i j) a

theorem scalarMatrixTensor_add_right (M : Matrix ι ι ℂ) (a b : A) :
    scalarMatrixTensor M (a + b) = scalarMatrixTensor M a + scalarMatrixTensor M b := by
  ext i j
  exact smul_add (M i j) a b

theorem scalarMatrixTensor_zero_left (a : A) : scalarMatrixTensor (0 : Matrix ι ι ℂ) a = 0 := by
  ext i j
  exact zero_smul ℂ a

theorem scalarMatrixTensor_zero_right (M : Matrix ι ι ℂ) : scalarMatrixTensor M (0 : A) = 0 := by
  ext i j
  change (M i j) • (0 : A) = 0
  exact smul_zero _

theorem scalarMatrixTensor_smul_left (c : ℂ) (M : Matrix ι ι ℂ) (a : A) :
    scalarMatrixTensor (c • M) a = c • scalarMatrixTensor M a := by
  ext i j
  exact mul_smul c (M i j) a

theorem scalarMatrixTensor_mul (M N : Matrix ι ι ℂ) (a b : A) :
    scalarMatrixTensor M a * scalarMatrixTensor N b = scalarMatrixTensor (M * N) (a * b) := by
  ext i j
  simp only [CStarMatrix.mul_apply, scalarMatrixTensor_apply, Matrix.mul_apply,
    Finset.sum_smul, smul_mul_smul]

theorem scalarMatrixTensor_one_one : scalarMatrixTensor (1 : Matrix ι ι ℂ) (1 : A) = 1 := by
  ext i j
  simp [scalarMatrixTensor, Matrix.one_apply, CStarMatrix.one_apply]

theorem scalarMatrixTensor_one_apply (a : A) (i j : ι) :
    scalarMatrixTensor (1 : Matrix ι ι ℂ) a i j = if i = j then a else 0 := by
  simp [scalarMatrixTensor, Matrix.one_apply]

theorem scalarMatrixTensor_star [StarRing A] [StarModule ℂ A] (M : Matrix ι ι ℂ) (a : A) :
    star (scalarMatrixTensor M a) = scalarMatrixTensor M.conjTranspose (star a) := by
  ext i j
  simp only [CStarMatrix.star_apply, scalarMatrixTensor_apply, Matrix.conjTranspose_apply, star_smul]

/-- Scalar matrices act as constant operators on every Fock branch. -/
def scalarMatrixEmbedding [StarRing A] [StarModule ℂ A] :
    Matrix ι ι ℂ →⋆ₐ[ℂ] CStarMatrix ι ι A where
  toFun M := scalarMatrixTensor M 1
  map_zero' := scalarMatrixTensor_zero_left 1
  map_one' := scalarMatrixTensor_one_one
  map_add' M N := scalarMatrixTensor_add_left M N 1
  map_mul' M N := by rw [scalarMatrixTensor_mul, one_mul]
  commutes' c := by
    ext i j
    simp [scalarMatrixTensor, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, CStarMatrix.smul_apply,
      Matrix.one_apply, CStarMatrix.one_apply]
  map_star' M := by rw [scalarMatrixTensor_star, star_one]; rfl

end EllipticLaw.Section4
