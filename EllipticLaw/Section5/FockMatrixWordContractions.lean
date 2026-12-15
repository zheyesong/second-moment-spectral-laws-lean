module

public import EllipticLaw.Section5.FockMatrixContractionBase
public import Mathlib.Tactic.NoncommRing

/-! # Matrix-coefficient prefix/suffix vacuum contractions -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def matrixWordProduct (Z : β → FockOperatorMatrix ι (κ × Bool)) : List β → FockOperatorMatrix ι (κ × Bool)
  | [] => 1
  | b :: W => Z b * matrixWordProduct Z W

theorem fockMatrixExpectation_add (X Y : FockOperatorMatrix ι (κ × Bool)) :
    fockMatrixExpectation (X + Y) = fockMatrixExpectation X + fockMatrixExpectation Y := by
  ext i j
  exact map_add fockVacuumState (X i j) (Y i j)

theorem fockMatrixExpectation_sum {δ : Type*} [Fintype δ]
    (X : δ → FockOperatorMatrix ι (κ × Bool)) :
    fockMatrixExpectation (∑ d, X d) = ∑ d, fockMatrixExpectation (X d) := by
  let F : FockOperatorMatrix ι (κ × Bool) →+ Matrix ι ι ℂ :=
    { toFun := fockMatrixExpectation
      map_zero' := by ext i j; exact map_zero fockVacuumState
      map_add' := fockMatrixExpectation_add }
  exact map_sum F X Finset.univ

theorem fockMatrix_word_contractions (a : κ × Bool)
    (Z : β → FockOperatorMatrix ι (κ × Bool)) (C : β → Matrix ι ι ℂ)
    (hComm : ∀ b, star (fockMatrixRightBranch (ι := ι) a) * Z b =
      Z b * star (fockMatrixRightBranch (ι := ι) a) + fockVacuumMatrixTensor (C b))
    (W : List β) (T : FockOperatorMatrix ι (κ × Bool)) :
    fockMatrixExpectation (T * star (fockMatrixRightBranch (ι := ι) a) * matrixWordProduct Z W) =
      ∑ k : Fin W.length, fockMatrixExpectation (T * matrixWordProduct Z (W.take k.val)) *
        C (W.get k) * fockMatrixExpectation (matrixWordProduct Z (W.drop (k.val + 1))) := by
  induction W generalizing T with
  | nil =>
    simp only [matrixWordProduct, mul_one, List.length_nil, Fin.sum_univ_zero]
    exact fockMatrixExpectation_rightAnnihilation_tail T a
  | cons b W ih =>
    have hExpand : T * star (fockMatrixRightBranch (ι := ι) a) * matrixWordProduct Z (b :: W) =
        (T * Z b) * star (fockMatrixRightBranch (ι := ι) a) * matrixWordProduct Z W +
          T * fockVacuumMatrixTensor (C b) * matrixWordProduct Z W := by
      rw [matrixWordProduct]
      calc
        _ = T * (star (fockMatrixRightBranch (ι := ι) a) * Z b) * matrixWordProduct Z W := by noncomm_ring
        _ = _ := by rw [hComm b]; noncomm_ring
    rw [hExpand, fockMatrixExpectation_add, ih, fockMatrixExpectation_vacuum_tensor_split]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, List.get_cons_succ', Fin.val_zero, Fin.val_succ,
      List.take_zero, matrixWordProduct, mul_one, zero_add, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, mul_assoc]
    exact add_comm _ _

theorem fockMatrix_word_head_recursion (M : Matrix ι ι ℂ) (a : κ × Bool)
    (Z : β → FockOperatorMatrix ι (κ × Bool)) (C : β → Matrix ι ι ℂ)
    (hComm : ∀ b, star (fockMatrixRightBranch (ι := ι) (flipFockLetter a)) * Z b =
      Z b * star (fockMatrixRightBranch (ι := ι) (flipFockLetter a)) + fockVacuumMatrixTensor (C b))
    (W : List β) :
    fockMatrixExpectation (scalarMatrixTensor M (fockLetter a) * matrixWordProduct Z W) =
      ∑ k : Fin W.length, M * fockMatrixExpectation (matrixWordProduct Z (W.take k.val)) *
        C (W.get k) * fockMatrixExpectation (matrixWordProduct Z (W.drop (k.val + 1))) := by
  rw [fockMatrixExpectation_head_to_rightAnnihilation]
  have hTensor : scalarMatrixTensor M
      (ContinuousLinearMap.adjoint (fockRightCreation (flipFockLetter a))) =
      scalarMatrixTensor M 1 * star (fockMatrixRightBranch (ι := ι) (flipFockLetter a)) := by
    simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
      ContinuousLinearMap.star_eq_adjoint, scalarMatrixTensor_mul, mul_one, one_mul]
  rw [hTensor, fockMatrix_word_contractions (flipFockLetter a) Z C hComm]
  exact Finset.sum_congr rfl (fun k _ => by rw [fockMatrixExpectation_constant_mul])

end EllipticLaw.Section5
