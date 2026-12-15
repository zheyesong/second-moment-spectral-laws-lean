module

public import EllipticLaw.Section4.FockMatrixCorner

/-! # Constant-matrix bimodularity and adjoint preservation of vacuum expectation -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem fockMatrixExpectation_star (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) :
    fockMatrixExpectation (star X) = (fockMatrixExpectation X).conjTranspose := by
  ext i j
  exact fockVacuumState_adjoint (X j i)

theorem fockMatrixExpectation_neg (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) :
    fockMatrixExpectation (-X) = -fockMatrixExpectation X := by
  ext i j
  exact map_neg fockVacuumState (X i j)

theorem fockMatrixExpectation_constant_mul (M : Matrix ι ι ℂ)
    (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) :
    fockMatrixExpectation (scalarMatrixTensor M 1 * X) = M * fockMatrixExpectation X := by
  ext i j
  simp only [fockMatrixExpectation, CStarMatrix.mul_apply, scalarMatrixTensor_apply,
    smul_mul_assoc, one_mul, map_sum, map_smul, smul_eq_mul, Matrix.mul_apply]

theorem fockMatrixExpectation_mul_constant (M : Matrix ι ι ℂ)
    (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) :
    fockMatrixExpectation (X * scalarMatrixTensor M 1) = fockMatrixExpectation X * M := by
  ext i j
  simp only [fockMatrixExpectation, CStarMatrix.mul_apply, scalarMatrixTensor_apply,
    mul_smul_comm, mul_one, map_sum, map_smul, smul_eq_mul, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem fockMatrixExpectation_constant_sandwich (M N : Matrix ι ι ℂ)
    (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) :
    fockMatrixExpectation (scalarMatrixTensor M 1 * X * scalarMatrixTensor N 1) =
      M * fockMatrixExpectation X * N := by
  rw [fockMatrixExpectation_mul_constant, fockMatrixExpectation_constant_mul]

end EllipticLaw.Section4
