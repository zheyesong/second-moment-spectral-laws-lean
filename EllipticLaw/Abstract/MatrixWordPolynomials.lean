module

public import EllipticLaw.Abstract.StarWordPolynomial
public import EllipticLaw.Section4.MatrixTracialState

/-! # Matrix amplification of formal joint star laws -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

abbrev MatrixWordPolynomial (ι α : Type*) := ι → ι → WordPolynomial α

def matrixWordPolynomialOne {ι α : Type*} [DecidableEq ι] : MatrixWordPolynomial ι α :=
  fun i j => if i = j then [(1, [])] else []

def matrixWordPolynomialMul {ι α : Type*} [Fintype ι] (P Q : MatrixWordPolynomial ι α) :
    MatrixWordPolynomial ι α := by
  classical
  exact fun i k => Finset.univ.toList.flatMap (fun j => wordPolynomialMul (P i j) (Q j k))

def matrixWordPolynomialStar {ι α : Type*} (σ : α → α) (P : MatrixWordPolynomial ι α) :
    MatrixWordPolynomial ι α := fun i j => wordPolynomialStar σ (P j i)

def matrixWordPolynomialWord {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (σ : α → α) (P : MatrixWordPolynomial ι α) : List Bool → MatrixWordPolynomial ι α
  | [] => matrixWordPolynomialOne
  | b :: W => matrixWordPolynomialMul (if b then matrixWordPolynomialStar σ P else P)
      (matrixWordPolynomialWord σ P W)

variable {ι α A B : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def matrixWordPolynomialEval (g : α → A) (P : MatrixWordPolynomial ι α) : CStarMatrix ι ι A :=
  CStarMatrix.ofMatrix (fun i j => wordPolynomialEval g (P i j))

theorem matrixWordPolynomialEval_one (g : α → A) :
    matrixWordPolynomialEval g (matrixWordPolynomialOne (ι := ι)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matrixWordPolynomialEval, matrixWordPolynomialOne,
    CStarMatrix.one_apply, h, wordPolynomialEval, wordEval]

theorem matrixWordPolynomialEval_mul (g : α → A) (P Q : MatrixWordPolynomial ι α) :
    matrixWordPolynomialEval g (matrixWordPolynomialMul P Q) =
      matrixWordPolynomialEval g P * matrixWordPolynomialEval g Q := by
  classical
  ext i k
  change wordPolynomialEval g (Finset.univ.toList.flatMap (fun j => wordPolynomialMul (P i j) (Q j k))) = _
  rw [wordPolynomialEval_flatMap]
  simp only [wordPolynomialEval_mul, Finset.sum_map_toList, CStarMatrix.mul_apply,
    matrixWordPolynomialEval, CStarMatrix.ofMatrix_apply]

theorem matrixWordPolynomialEval_star (g : α → A) (σ : α → α)
    (hσ : ∀ a, g (σ a) = star (g a)) (P : MatrixWordPolynomial ι α) :
    matrixWordPolynomialEval g (matrixWordPolynomialStar σ P) = star (matrixWordPolynomialEval g P) := by
  ext i j
  exact wordPolynomialEval_star g σ hσ (P j i)

theorem matrixWordPolynomialEval_word (g : α → A) (σ : α → α)
    (hσ : ∀ a, g (σ a) = star (g a)) (P : MatrixWordPolynomial ι α) (W : List Bool) :
    matrixWordPolynomialEval g (matrixWordPolynomialWord σ P W) =
      wordEval (fun b => if b then star (matrixWordPolynomialEval g P) else matrixWordPolynomialEval g P) W := by
  induction W with
  | nil => exact matrixWordPolynomialEval_one g
  | cons b W ih =>
    rw [matrixWordPolynomialWord, matrixWordPolynomialEval_mul, ih]
    cases b
    · rfl
    · change matrixWordPolynomialEval g (matrixWordPolynomialStar σ P) * _ = _
      rw [matrixWordPolynomialEval_star g σ hσ]; rfl

theorem matrixWordPolynomial_expectation_eq (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (g : α → A) (h : α → B) (hWords : ∀ W, φ (wordEval g W) = ψ (wordEval h W))
    (P : MatrixWordPolynomial ι α) :
    matrixTraceState φ (matrixWordPolynomialEval g P) =
      matrixTraceState ψ (matrixWordPolynomialEval h P) := by
  simp only [matrixTraceState_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact wordPolynomial_expectation_eq φ.toLinearMap ψ.toLinearMap g h hWords (P i i)

end EllipticLaw.Abstract
