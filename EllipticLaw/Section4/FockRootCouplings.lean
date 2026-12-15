module

public import EllipticLaw.Section4.FockMatrixBranches

/-! # Root-to-branch couplings of creation and annihilation operators -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α : Type*} [DecidableEq α]

theorem fockVacuumProjection_mul_creation (a : α) :
    fockVacuumProjection * fockCreation a = 0 := by
  apply fockOperator_ext_single
  intro w c
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    fockCreation_single, fockVacuumProjection_single, List.cons_ne_nil, if_false,
    ContinuousLinearMap.zero_apply]

theorem fockAnnihilation_mul_vacuumProjection (a : α) :
    ContinuousLinearMap.adjoint (fockCreation a) * fockVacuumProjection = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (fockVacuumProjection_mul_creation a)
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    fockVacuumProjection_adjoint, map_zero] using h

theorem fockVacuumProjection_mul_rightCreation (a : α) :
    fockVacuumProjection * fockRightCreation a = 0 := by
  simpa only [ContinuousLinearMap.mul_def] using fockVacuumProjection_rightCreation a

theorem fock_root_annihilation_branch (c a : α) :
    fockVacuumProjection * ContinuousLinearMap.adjoint (fockCreation c) * fockRightCreation a =
      if c = a then fockVacuumProjection else 0 := by
  have h : ContinuousLinearMap.adjoint (fockCreation c) * fockRightCreation a =
      fockRightCreation a * ContinuousLinearMap.adjoint (fockCreation c) +
        if c = a then fockVacuumProjection else 0 := by
    simpa only [ContinuousLinearMap.mul_def] using fockAnnihilation_rightCreation_commutator c a
  rw [mul_assoc, h, mul_add, ← mul_assoc, fockVacuumProjection_mul_rightCreation,
    zero_mul, zero_add]
  by_cases hca : c = a <;> simp [hca, fockVacuumProjection_mul_self]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fockMatrixRootProjection_star :
    star (fockMatrixRootProjection : FockOperatorMatrix ι α) = fockMatrixRootProjection := by
  rw [fockMatrixRootProjection, fockVacuumMatrixTensor_star, Matrix.conjTranspose_one]

theorem fockMatrix_root_tensor_branch (a : α) (M : Matrix ι ι ℂ)
    (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockMatrixRootProjection * scalarMatrixTensor M T * fockMatrixRightBranch a =
      scalarMatrixTensor M (fockVacuumProjection * T * fockRightCreation a) := by
  simp only [fockMatrixRootProjection, fockVacuumMatrixTensor, fockMatrixRightBranch,
    scalarMatrixTensor_mul, one_mul, mul_one]

theorem fockMatrix_root_constant_branch (a : α) (M : Matrix ι ι ℂ) :
    fockMatrixRootProjection * scalarMatrixTensor M 1 * fockMatrixRightBranch a = 0 := by
  rw [fockMatrix_root_tensor_branch, mul_one, fockVacuumProjection_mul_rightCreation,
    scalarMatrixTensor_zero_right]

theorem fockMatrix_root_creation_branch (a c : α) (M : Matrix ι ι ℂ) :
    fockMatrixRootProjection * scalarMatrixTensor M (fockCreation c) * fockMatrixRightBranch a = 0 := by
  rw [fockMatrix_root_tensor_branch, fockVacuumProjection_mul_creation, zero_mul,
    scalarMatrixTensor_zero_right]

theorem fockMatrix_root_annihilation_branch (a c : α) (M : Matrix ι ι ℂ) :
    fockMatrixRootProjection * scalarMatrixTensor M (ContinuousLinearMap.adjoint (fockCreation c)) * fockMatrixRightBranch a =
      if c = a then fockVacuumMatrixTensor M else 0 := by
  rw [fockMatrix_root_tensor_branch, fock_root_annihilation_branch]
  by_cases hca : c = a <;> simp [hca, fockVacuumMatrixTensor, scalarMatrixTensor_zero_right]

theorem fockMatrix_root_constant_corner (M : Matrix ι ι ℂ) :
    (fockMatrixRootProjection : FockOperatorMatrix ι α) * scalarMatrixTensor M 1 * fockMatrixRootProjection =
      fockVacuumMatrixTensor M := by
  simp only [fockMatrixRootProjection, fockVacuumMatrixTensor, scalarMatrixTensor_mul,
    one_mul, mul_one, fockVacuumProjection_mul_self]

theorem fockMatrix_root_creation_corner (c : α) (M : Matrix ι ι ℂ) :
    fockMatrixRootProjection * scalarMatrixTensor M (fockCreation c) *
      (fockMatrixRootProjection : FockOperatorMatrix ι α) = 0 := by
  simp only [fockMatrixRootProjection, fockVacuumMatrixTensor, scalarMatrixTensor_mul,
    one_mul, mul_one, fockVacuumProjection_mul_creation, zero_mul, scalarMatrixTensor_zero_right]

theorem fockMatrix_root_annihilation_corner (c : α) (M : Matrix ι ι ℂ) :
    fockMatrixRootProjection * scalarMatrixTensor M (ContinuousLinearMap.adjoint (fockCreation c)) *
      (fockMatrixRootProjection : FockOperatorMatrix ι α) = 0 := by
  simp only [fockMatrixRootProjection, fockVacuumMatrixTensor, scalarMatrixTensor_mul,
    one_mul, mul_one, mul_assoc, fockAnnihilation_mul_vacuumProjection,
    mul_zero, scalarMatrixTensor_zero_right]

end EllipticLaw.Section4
