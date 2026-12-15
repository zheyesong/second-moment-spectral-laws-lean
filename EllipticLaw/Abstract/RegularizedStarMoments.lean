module

public import EllipticLaw.Abstract.WordPolynomialAlgebra
public import EllipticLaw.Abstract.CFCMomentTransfer

/-! # Star-distribution determines every regularized squared-modulus moment -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def starLetter (X : A) (b : Bool) : A := if b then star X else X

def SameStarMoments (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ) (X : A) (Y : B) : Prop :=
  ∀ W : List Bool, φ (wordEval (starLetter X) W) = ψ (wordEval (starLetter Y) W)

def regularizedSquaredModulus (X : A) (η : ℝ) (z : ℂ) : A :=
  let T := X - algebraMap ℂ A z
  T * star T + (η ^ 2) • 1

def shiftedWordPolynomial (z : ℂ) : WordPolynomial Bool := [(1, [false]), (-z, [])]

def adjointShiftedWordPolynomial (z : ℂ) : WordPolynomial Bool := [(1, [true]), (-star z, [])]

def regularizedWordPolynomial (η : ℝ) (z : ℂ) : WordPolynomial Bool :=
  wordPolynomialMul (shiftedWordPolynomial z) (adjointShiftedWordPolynomial z) ++
    [(((η ^ 2 : ℝ) : ℂ), [])]

theorem shiftedWordPolynomial_eval (X : A) (z : ℂ) :
    wordPolynomialEval (starLetter X) (shiftedWordPolynomial z) = X - algebraMap ℂ A z := by
  simp [shiftedWordPolynomial, wordPolynomialEval, wordEval, starLetter,
    Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

theorem adjointShiftedWordPolynomial_eval (X : A) (z : ℂ) :
    wordPolynomialEval (starLetter X) (adjointShiftedWordPolynomial z) = star (X - algebraMap ℂ A z) := by
  simp [adjointShiftedWordPolynomial, wordPolynomialEval, wordEval, starLetter,
    Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, star_add, star_smul]

theorem regularizedWordPolynomial_eval (X : A) (η : ℝ) (z : ℂ) :
    wordPolynomialEval (starLetter X) (regularizedWordPolynomial η z) = regularizedSquaredModulus X η z := by
  rw [regularizedWordPolynomial, wordPolynomialEval_append, wordPolynomialEval_mul,
    shiftedWordPolynomial_eval, adjointShiftedWordPolynomial_eval]
  simp only [wordPolynomialEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, wordEval, List.prod_nil, add_zero]
  rfl

theorem regularizedSquaredModulus_moments_eq (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (X : A) (Y : B) (hLaw : SameStarMoments φ ψ X Y) (η : ℝ) (z : ℂ) (k : ℕ) :
    φ (regularizedSquaredModulus X η z ^ k) = ψ (regularizedSquaredModulus Y η z ^ k) := by
  have h := wordPolynomial_expectation_eq φ.toLinearMap ψ.toLinearMap (starLetter X) (starLetter Y)
    hLaw (wordPolynomialPow (regularizedWordPolynomial η z) k)
  simpa only [wordPolynomialEval_pow, regularizedWordPolynomial_eval,
    ContinuousLinearMap.coe_coe] using h

end EllipticLaw.Abstract
