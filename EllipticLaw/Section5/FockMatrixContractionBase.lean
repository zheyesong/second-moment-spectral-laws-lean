module

public import EllipticLaw.Section4.FockMatrixBranches
public import EllipticLaw.Section4.FockExpectationCovariance
public import EllipticLaw.Section4.FockWordOperators

/-! # Literal matrix-valued vacuum contraction identities -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

theorem fockOperatorMatrix_mul_tensor_one_entry
    (X : FockOperatorMatrix ι (κ × Bool)) (Q : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) (i j : ι) :
    (X * scalarMatrixTensor (1 : Matrix ι ι ℂ) Q) i j = X i j * Q := by
  classical
  simp only [CStarMatrix.mul_apply, scalarMatrixTensor_one_apply, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem fockMatrixExpectation_vacuum_split
    (X Y : FockOperatorMatrix ι (κ × Bool)) :
    fockMatrixExpectation (X * fockMatrixRootProjection * Y) =
      fockMatrixExpectation X * fockMatrixExpectation Y := by
  ext i j
  change fockVacuumState (((X * (fockMatrixRootProjection : FockOperatorMatrix ι (κ × Bool))) * Y) i j) = _
  rw [CStarMatrix.mul_apply, map_sum]
  change (∑ k, fockVacuumState ((X * (fockMatrixRootProjection : FockOperatorMatrix ι (κ × Bool))) i k * Y k j)) =
    ∑ k, fockVacuumState (X i k) * fockVacuumState (Y k j)
  apply Finset.sum_congr rfl
  intro k _
  rw [fockMatrixRootProjection, fockVacuumMatrixTensor,
    fockOperatorMatrix_mul_tensor_one_entry, fockVacuumState_vacuum_projection]

theorem fockMatrixExpectation_vacuum_tensor_split
    (X Y : FockOperatorMatrix ι (κ × Bool)) (M : Matrix ι ι ℂ) :
    fockMatrixExpectation (X * fockVacuumMatrixTensor M * Y) =
      fockMatrixExpectation X * M * fockMatrixExpectation Y := by
  have hM : fockVacuumMatrixTensor M =
      scalarMatrixTensor M 1 * (fockMatrixRootProjection : FockOperatorMatrix ι (κ × Bool)) := by
    simp only [fockVacuumMatrixTensor, fockMatrixRootProjection, scalarMatrixTensor_mul, mul_one, one_mul]
  rw [hM, ← mul_assoc X, fockMatrixExpectation_vacuum_split, fockMatrixExpectation_mul_constant]

theorem fockMatrixExpectation_rightAnnihilation_tail
    (X : FockOperatorMatrix ι (κ × Bool)) (a : κ × Bool) :
    fockMatrixExpectation (X * star (fockMatrixRightBranch (ι := ι) a)) = 0 := by
  have hA : star (fockMatrixRightBranch (ι := ι) a) =
      scalarMatrixTensor 1 (ContinuousLinearMap.adjoint (fockRightCreation a)) := by
    simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
      ContinuousLinearMap.star_eq_adjoint]
  ext i j
  change fockVacuumState ((X * star (fockMatrixRightBranch (ι := ι) a)) i j) = 0
  rw [hA, fockOperatorMatrix_mul_tensor_one_entry, fockVacuumState_rightAnnihilation_tail]

theorem fockMatrixExpectation_head_to_rightAnnihilation (M : Matrix ι ι ℂ) (a : κ × Bool)
    (X : FockOperatorMatrix ι (κ × Bool)) :
    fockMatrixExpectation (scalarMatrixTensor M (fockLetter a) * X) =
      fockMatrixExpectation (scalarMatrixTensor M
        (ContinuousLinearMap.adjoint (fockRightCreation (flipFockLetter a))) * X) := by
  ext i j
  simp only [fockMatrixExpectation, CStarMatrix.mul_apply, scalarMatrixTensor_apply,
    smul_mul_assoc, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact fockVacuumState_head_to_rightAnnihilation a (X k j)

theorem fockMatrix_rightAnnihilation_letter_commutator (M : Matrix ι ι ℂ) (a b : κ × Bool) :
    star (fockMatrixRightBranch (ι := ι) a) * scalarMatrixTensor M (fockLetter b) =
      scalarMatrixTensor M (fockLetter b) * star (fockMatrixRightBranch a) +
        if a = b then fockVacuumMatrixTensor M else 0 := by
  classical
  simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
    ContinuousLinearMap.star_eq_adjoint, scalarMatrixTensor_mul, one_mul, mul_one]
  rw [fockRightAnnihilation_letter_commutator, scalarMatrixTensor_add_right]
  congr 1
  by_cases hab : a = b
  · simp only [if_pos hab, fockVacuumMatrixTensor]
  · simp only [if_neg hab, scalarMatrixTensor_zero_right]

end EllipticLaw.Section5
