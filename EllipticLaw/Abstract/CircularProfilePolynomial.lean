module

public import EllipticLaw.Abstract.JointLawAmplification

/-! # The literal deformed profile matrix as a matrix word polynomial -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def deformedProfileMatrix (S : Profile ι) (a : ι → ℂ) (c : ι × ι → A) : CStarMatrix ι ι A :=
  CStarMatrix.ofMatrix (fun i j => (if i = j then algebraMap ℂ A (a i) else 0) +
    (Real.sqrt (S i j) : ℂ) • c (i, j))

def profileMatrixWordPolynomial (S : Profile ι) (a : ι → ℂ) :
    MatrixWordPolynomial ι ((ι × ι) × Bool) := fun i j =>
  (if i = j then [(a i, [])] else []) ++ [((Real.sqrt (S i j) : ℂ), [((i, j), false)])]

theorem profileMatrixWordPolynomial_eval (S : Profile ι) (a : ι → ℂ) (c : ι × ι → A) :
    matrixWordPolynomialEval (jointStarLetter c) (profileMatrixWordPolynomial S a) =
      deformedProfileMatrix S a c := by
  ext i j
  by_cases hij : i = j <;> simp [matrixWordPolynomialEval, profileMatrixWordPolynomial,
    wordPolynomialEval, wordEval, jointStarLetter, deformedProfileMatrix, hij,
    Algebra.algebraMap_eq_smul_one]

theorem deformedProfileMatrix_fock (S : Profile ι) (a : ι → ℂ) :
    deformedProfileMatrix S a (fockCircularGenerator (κ := ι × ι)) = fockDeformedMatrix S a := rfl

end EllipticLaw.Abstract
