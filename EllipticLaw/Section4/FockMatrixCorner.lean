module

public import EllipticLaw.Section4.FockVacuumState
public import EllipticLaw.Section4.FockRightResolution
public import EllipticLaw.Section4.ScalarMatrixTensor

/-! # The exact scalar-matrix vacuum corner of Fock operators -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α : Type*} [DecidableEq α]

theorem fockVacuumProjection_mul_self :
    (fockVacuumProjection (α := α)) * fockVacuumProjection = fockVacuumProjection := by
  apply fockOperator_ext_single
  intro w c
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, fockVacuumProjection_single]
  by_cases hw : w = []
  · subst w
    simp [fockVacuumProjection_single]
  · simp [hw]

theorem fockVacuumState_projection : fockVacuumState (fockVacuumProjection (α := α)) = 1 := by
  rw [fockVacuumState_coordinate]
  change fockVacuumProjection (lp.single 2 [] 1) [] = 1
  rw [fockVacuumProjection_single, if_pos rfl, lp.single_apply_self]

theorem fockVacuumProjection_sandwich (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockVacuumProjection * T * fockVacuumProjection = fockVacuumState T • fockVacuumProjection := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, fockVacuumProjection, InnerProductSpace.rankOne_apply,
    map_smul, inner_smul_right, smul_smul, fockVacuumState_inner]
  congr 1
  exact mul_comm _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fockMatrixExpectation (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) : Matrix ι ι ℂ :=
  fun i j => fockVacuumState (X i j)

def fockVacuumMatrixTensor (M : Matrix ι ι ℂ) :
    CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α) := scalarMatrixTensor M fockVacuumProjection

theorem fockMatrixExpectation_vacuumTensor (M : Matrix ι ι ℂ) :
    fockMatrixExpectation (fockVacuumMatrixTensor (α := α) M) = M := by
  ext i j
  simp only [fockMatrixExpectation, fockVacuumMatrixTensor, scalarMatrixTensor_apply,
    map_smul, fockVacuumState_projection, smul_eq_mul, mul_one]

theorem fockVacuumMatrixTensor_injective : Function.Injective (fockVacuumMatrixTensor (ι := ι) (α := α)) := by
  intro M N h
  have hh := congrArg fockMatrixExpectation h
  simpa only [fockMatrixExpectation_vacuumTensor] using hh

theorem fockVacuumMatrixTensor_mul (M N : Matrix ι ι ℂ) :
    fockVacuumMatrixTensor (α := α) M * fockVacuumMatrixTensor N = fockVacuumMatrixTensor (M * N) := by
  rw [fockVacuumMatrixTensor, fockVacuumMatrixTensor, scalarMatrixTensor_mul, fockVacuumProjection_mul_self]
  rfl

theorem fockVacuumMatrixTensor_star (M : Matrix ι ι ℂ) :
    star (fockVacuumMatrixTensor (α := α) M) = fockVacuumMatrixTensor M.conjTranspose := by
  rw [fockVacuumMatrixTensor, scalarMatrixTensor_star, ContinuousLinearMap.star_eq_adjoint,
    fockVacuumProjection_adjoint]
  rfl

/-- Compression to the vacuum corner is exactly the entrywise vacuum expectation. -/
theorem fockMatrix_vacuum_corner (X : CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)) :
    fockVacuumMatrixTensor (1 : Matrix ι ι ℂ) * X * fockVacuumMatrixTensor 1 =
      fockVacuumMatrixTensor (fockMatrixExpectation X) := by
  apply CStarMatrix.ext
  intro i j
  simp only [fockVacuumMatrixTensor, CStarMatrix.mul_apply, scalarMatrixTensor_one_apply,
    scalarMatrixTensor_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    fockMatrixExpectation, fockVacuumProjection_sandwich]

end EllipticLaw.Section4
