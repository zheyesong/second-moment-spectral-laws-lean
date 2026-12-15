module

public import EllipticLaw.Section5.FockMatrixWordContractions

/-! # Literal Fock word contractions with constant and circular matrix coefficients -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

abbrev MatrixFockCoefficientLetter (ι κ : Type*) := Matrix ι ι ℂ × Option (κ × Bool)

def matrixCoefficientLetterOperator (p : MatrixFockCoefficientLetter ι κ) : FockOperatorMatrix ι (κ × Bool) :=
  match p.2 with
  | none => scalarMatrixTensor p.1 1
  | some b => scalarMatrixTensor p.1 (fockLetter b)

def matrixCoefficientContraction (a : κ × Bool) (p : MatrixFockCoefficientLetter ι κ) : Matrix ι ι ℂ :=
  match p.2 with
  | none => 0
  | some b => if a = b then p.1 else 0

theorem matrixCoefficientLetter_commutator (a : κ × Bool) (p : MatrixFockCoefficientLetter ι κ) :
    star (fockMatrixRightBranch (ι := ι) a) * matrixCoefficientLetterOperator p =
      matrixCoefficientLetterOperator p * star (fockMatrixRightBranch (ι := ι) a) +
        fockVacuumMatrixTensor (matrixCoefficientContraction a p) := by
  rcases p with ⟨M, b⟩
  cases b with
  | none =>
    simp only [matrixCoefficientLetterOperator, matrixCoefficientContraction, fockVacuumMatrixTensor,
      scalarMatrixTensor_zero_left, add_zero, fockMatrixRightBranch, scalarMatrixTensor_star,
      Matrix.conjTranspose_one, ContinuousLinearMap.star_eq_adjoint, scalarMatrixTensor_mul, one_mul, mul_one]
  | some b =>
    have h := fockMatrix_rightAnnihilation_letter_commutator M a b
    by_cases hab : a = b
    · simpa only [matrixCoefficientLetterOperator, matrixCoefficientContraction, if_pos hab] using h
    · simpa only [matrixCoefficientLetterOperator, matrixCoefficientContraction, if_neg hab,
        fockVacuumMatrixTensor, scalarMatrixTensor_zero_left] using h

theorem fockMatrix_coefficient_word_contractions (a : κ × Bool)
    (W : List (MatrixFockCoefficientLetter ι κ)) (T : FockOperatorMatrix ι (κ × Bool)) :
    fockMatrixExpectation (T * star (fockMatrixRightBranch (ι := ι) a) *
      matrixWordProduct matrixCoefficientLetterOperator W) =
      ∑ k : Fin W.length,
        fockMatrixExpectation (T * matrixWordProduct matrixCoefficientLetterOperator (W.take k.val)) *
          matrixCoefficientContraction a (W.get k) *
            fockMatrixExpectation (matrixWordProduct matrixCoefficientLetterOperator (W.drop (k.val + 1))) :=
  fockMatrix_word_contractions a matrixCoefficientLetterOperator (matrixCoefficientContraction a)
    (matrixCoefficientLetter_commutator a) W T

theorem fockMatrix_coefficient_word_head_recursion (M : Matrix ι ι ℂ) (a : κ × Bool)
    (W : List (MatrixFockCoefficientLetter ι κ)) :
    fockMatrixExpectation (scalarMatrixTensor M (fockLetter a) *
      matrixWordProduct matrixCoefficientLetterOperator W) =
      ∑ k : Fin W.length, M *
        fockMatrixExpectation (matrixWordProduct matrixCoefficientLetterOperator (W.take k.val)) *
          matrixCoefficientContraction (flipFockLetter a) (W.get k) *
            fockMatrixExpectation (matrixWordProduct matrixCoefficientLetterOperator (W.drop (k.val + 1))) := by
  rw [fockMatrixExpectation_head_to_rightAnnihilation]
  have hTensor : scalarMatrixTensor M
      (ContinuousLinearMap.adjoint (fockRightCreation (flipFockLetter a))) =
      scalarMatrixTensor M 1 * star (fockMatrixRightBranch (ι := ι) (flipFockLetter a)) := by
    simp only [fockMatrixRightBranch, scalarMatrixTensor_star, Matrix.conjTranspose_one,
      ContinuousLinearMap.star_eq_adjoint, scalarMatrixTensor_mul, mul_one, one_mul]
  rw [hTensor, fockMatrix_coefficient_word_contractions]
  exact Finset.sum_congr rfl (fun k _ => by rw [fockMatrixExpectation_constant_mul])

end EllipticLaw.Section5
