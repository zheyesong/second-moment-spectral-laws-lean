module

public import EllipticLaw.Appendix.MatrixOperatorEntryBounds
public import EllipticLaw.Appendix.CoefficientPointwiseBounds
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # Euclidean operator bounds from the squared Frobenius energy -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_mulVec_norm_square_le_frobenius (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖^2 ≤ matrixFrobeniusSq A*‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Matrix.ofLp_toEuclideanCLM]
  calc
    (∑ i, ‖(A *ᵥ x) i‖^2) ≤ ∑ i, (∑ j, ‖A i j‖^2)*(∑ j, ‖x j‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact complex_sum_mul_norm_sq_le (A i) (fun j => x j)
    _ = matrixFrobeniusSq A*‖x‖^2 := by
      rw [← Finset.sum_mul,EuclideanSpace.norm_sq_eq]
      rfl

theorem matrix_operator_norm_le_sqrt_frobenius (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ Real.sqrt (matrixFrobeniusSq A) := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (matrixFrobeniusSq_nonneg A)]
  exact matrix_mulVec_norm_square_le_frobenius A x

theorem matrix_operator_norm_square_le_frobenius (A : Matrix ι ι ℂ) :
    ‖A‖^2 ≤ matrixFrobeniusSq A := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (matrix_operator_norm_le_sqrt_frobenius A) 2
  rwa [Real.sq_sqrt (matrixFrobeniusSq_nonneg A)] at hh

def matrixEntryLinear (i j : ι) : (Matrix ι ι ℂ) →ₗ[ℂ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixEntryCLM (i j : ι) : (Matrix ι ι ℂ) →L[ℂ] ℂ :=
  (matrixEntryLinear i j).mkContinuous 1 (fun A => by
    simpa only [matrixEntryLinear,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using matrix_entry_norm_le_operator A i j)

@[simp] theorem matrixEntryCLM_apply (i j : ι) (A : Matrix ι ι ℂ) : matrixEntryCLM i j A = A i j := rfl

theorem matrixEntryCLM_norm_le_one (i j : ι) : ‖matrixEntryCLM i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simpa only [matrixEntryCLM_apply,one_mul] using matrix_entry_norm_le_operator A i j

end EllipticLaw
