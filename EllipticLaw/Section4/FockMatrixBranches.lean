module

public import EllipticLaw.Section4.FockMatrixCorner
public import EllipticLaw.Section4.FiniteBranchSchur

/-! # Matrix-valued Fock branches and their exact cavity compressions -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

abbrev FockOperatorMatrix (ι α : Type*) := CStarMatrix ι ι (WordFockSpace α →L[ℂ] WordFockSpace α)

theorem scalarMatrixTensor_sum_right {B β : Type*} [Ring B] [Algebra ℂ B] [Fintype β]
    (M : Matrix ι ι ℂ) (f : β → B) :
    scalarMatrixTensor M (∑ b, f b) = ∑ b, scalarMatrixTensor M (f b) := by
  let F : B →+ CStarMatrix ι ι B :=
    { toFun := scalarMatrixTensor M
      map_zero' := scalarMatrixTensor_zero_right M
      map_add' := scalarMatrixTensor_add_right M }
  exact map_sum F f Finset.univ

def fockMatrixRightBranch (a : α) : FockOperatorMatrix ι α :=
  scalarMatrixTensor 1 (fockRightCreation a)

def fockMatrixRootProjection : FockOperatorMatrix ι α :=
  fockVacuumMatrixTensor 1

theorem fockMatrixRootProjection_idempotent :
    (fockMatrixRootProjection : FockOperatorMatrix ι α) * fockMatrixRootProjection = fockMatrixRootProjection := by
  simp only [fockMatrixRootProjection, fockVacuumMatrixTensor_mul, one_mul]

theorem fockMatrixRightBranch_star_mul (a b : α) :
    star (fockMatrixRightBranch (ι := ι) a) * fockMatrixRightBranch b =
      if a = b then 1 else 0 := by
  have hOp : star (fockRightCreation a) * fockRightCreation b =
      if a = b then (1 : WordFockSpace α →L[ℂ] WordFockSpace α) else 0 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def] using fockRightAnnihilation_rightCreation a b
  simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
    scalarMatrixTensor_mul, one_mul]
  rw [hOp]
  by_cases hab : a = b <;> simp [hab, scalarMatrixTensor_one_one, scalarMatrixTensor_zero_right]

theorem fockMatrixRightBranch_star_root (a : α) :
    star (fockMatrixRightBranch (ι := ι) a) * fockMatrixRootProjection = 0 := by
  have hOp : star (fockRightCreation a) * fockVacuumProjection = 0 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      fockRightAnnihilation_vacuumProjection a
  simp only [fockMatrixRightBranch, fockMatrixRootProjection, fockVacuumMatrixTensor,
    scalarMatrixTensor_star, Matrix.conjTranspose_one, scalarMatrixTensor_mul, one_mul]
  rw [hOp, scalarMatrixTensor_zero_right]

theorem fockMatrix_branch_resolution [Fintype α] :
    (∑ a : α, fockMatrixRightBranch (ι := ι) a * star (fockMatrixRightBranch a)) =
      1 - (fockMatrixRootProjection : FockOperatorMatrix ι α) := by
  have hOp : fockVacuumProjection + (∑ a : α, fockRightCreation a * star (fockRightCreation a)) =
      (1 : WordFockSpace α →L[ℂ] WordFockSpace α) := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def] using (fock_right_branch_resolution (α := α))
  have hTensor := congrArg (scalarMatrixTensor (1 : Matrix ι ι ℂ)) hOp
  rw [scalarMatrixTensor_add_right, scalarMatrixTensor_sum_right, scalarMatrixTensor_one_one] at hTensor
  have hSum : (∑ a : α, fockMatrixRightBranch (ι := ι) a * star (fockMatrixRightBranch a)) =
      ∑ a : α, scalarMatrixTensor (1 : Matrix ι ι ℂ) (fockRightCreation a * star (fockRightCreation a)) := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
      scalarMatrixTensor_mul, one_mul]
  rw [hSum]
  change _ = 1 - scalarMatrixTensor 1 fockVacuumProjection
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hTensor)

/-- Any operator cavity identity lifts to matrices with scalar coefficients. -/
theorem fockMatrix_branch_tensor_cavity (a b : α) (M : Matrix ι ι ℂ)
    (T : WordFockSpace α →L[ℂ] WordFockSpace α)
    (hT : star (fockRightCreation a) * T * fockRightCreation b = if a = b then T else 0) :
    star (fockMatrixRightBranch (ι := ι) a) * scalarMatrixTensor M T * fockMatrixRightBranch b =
      if a = b then scalarMatrixTensor M T else 0 := by
  simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
    scalarMatrixTensor_mul, one_mul, mul_one]
  rw [hT]
  by_cases hab : a = b <;> simp [hab, scalarMatrixTensor_zero_right]

theorem fockMatrix_branch_constant_cavity (a b : α) (M : Matrix ι ι ℂ) :
    star (fockMatrixRightBranch (ι := ι) a) * scalarMatrixTensor M 1 * fockMatrixRightBranch b =
      if a = b then scalarMatrixTensor M 1 else 0 := by
  apply fockMatrix_branch_tensor_cavity
  simpa only [mul_one, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] using fockRightAnnihilation_rightCreation a b

theorem fockMatrix_branch_creation_cavity (a b c : α) (M : Matrix ι ι ℂ) :
    star (fockMatrixRightBranch (ι := ι) a) * scalarMatrixTensor M (fockCreation c) * fockMatrixRightBranch b =
      if a = b then scalarMatrixTensor M (fockCreation c) else 0 := by
  apply fockMatrix_branch_tensor_cavity
  simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using fock_right_branch_creation_cavity a c b

theorem fockMatrix_branch_annihilation_cavity (a b c : α) (M : Matrix ι ι ℂ) :
    star (fockMatrixRightBranch (ι := ι) a) * scalarMatrixTensor M (ContinuousLinearMap.adjoint (fockCreation c)) *
      fockMatrixRightBranch b =
      if a = b then scalarMatrixTensor M (ContinuousLinearMap.adjoint (fockCreation c)) else 0 := by
  apply fockMatrix_branch_tensor_cavity
  simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using fock_right_branch_annihilation_cavity a c b

end EllipticLaw.Section4
