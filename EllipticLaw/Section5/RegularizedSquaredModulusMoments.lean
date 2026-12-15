module

public import EllipticLaw.Section5.ProfileWordPolynomialAlgebra

/-! # All moments of the actual regularized squared modulus converge -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

def deformationWordPolynomial (z : ℂ) : ProfileWordPolynomial :=
  [(1, [.diagonal false]), (1, [.circular false]), (-z, [])]

def adjointDeformationWordPolynomial (z : ℂ) : ProfileWordPolynomial :=
  [(1, [.diagonal true]), (1, [.circular true]), (-star z, [])]

def regularizedModulusWordPolynomial (η : ℝ) (z : ℂ) : ProfileWordPolynomial :=
  profileWordPolynomialMul (deformationWordPolynomial z) (adjointDeformationWordPolynomial z) ++
    [(((η ^ 2 : ℝ) : ℂ), [])]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem deformationWordPolynomial_eval (S : Profile ι) (a : ι → ℂ) (z : ℂ) :
    profileWordPolynomialEval S a (deformationWordPolynomial z) =
      fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z := by
  simp [deformationWordPolynomial, profileWordPolynomialEval, profileCStarWord,
    profileCStarWordLetter, fockDeformedMatrix, Algebra.algebraMap_eq_smul_one,
    sub_eq_add_neg, add_assoc, neg_smul]
  exact neg_smul z (1 : FockProfileMatrixAlgebra ι)

theorem adjointDeformationWordPolynomial_eval (S : Profile ι) (a : ι → ℂ) (z : ℂ) :
    profileWordPolynomialEval S a (adjointDeformationWordPolynomial z) =
      star (fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z) := by
  simp [adjointDeformationWordPolynomial, profileWordPolynomialEval, profileCStarWord,
    profileCStarWordLetter, fockDeformedMatrix, Algebra.algebraMap_eq_smul_one,
    sub_eq_add_neg, star_add (R := FockProfileMatrixAlgebra ι),
    star_one (R := FockProfileMatrixAlgebra ι), add_assoc, neg_smul]
  exact neg_smul (star z) (1 : FockProfileMatrixAlgebra ι)

theorem regularizedModulusWordPolynomial_eval (S : Profile ι) (a : ι → ℂ)
    (η : ℝ) (z : ℂ) :
    profileWordPolynomialEval S a (regularizedModulusWordPolynomial η z) =
      fockRegularizedSquaredModulus S a η z := by
  rw [regularizedModulusWordPolynomial, profileWordPolynomialEval_append,
    profileWordPolynomialEval_mul, deformationWordPolynomial_eval,
    adjointDeformationWordPolynomial_eval]
  simp only [profileWordPolynomialEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, profileCStarWord, List.prod_nil, add_zero]
  unfold fockRegularizedSquaredModulus
  congr 1

theorem regularizedSquaredModulus_moments_converge (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) (η : ℝ) (z : ℂ) (k : ℕ) :
    ∃ c : ℂ, Tendsto (fun n => fockNormalizedMatrixTrace
      (fockRegularizedSquaredModulus (S.S n) (a n) η z ^ k)) atTop (nhds c) := by
  simpa only [profileWordPolynomialEval_pow, regularizedModulusWordPolynomial_eval] using
    profileWordPolynomial_trace_converges S a hMarked hSym
      (profileWordPolynomialPow (regularizedModulusWordPolynomial η z) k)

end EllipticLaw.Section5
