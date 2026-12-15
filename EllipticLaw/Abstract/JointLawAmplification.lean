module

public import EllipticLaw.Abstract.MatrixWordPolynomials
public import EllipticLaw.Abstract.RegularizedLogTransfer

/-! # Joint circular moments determine star laws after matrix polynomial evaluation -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def jointStarLetter {κ A : Type*} [Star A] (c : κ → A) (a : κ × Bool) : A :=
  if a.2 then star (c a.1) else c a.1

def flipStarIndex {κ : Type*} (a : κ × Bool) : κ × Bool := (a.1, !a.2)

theorem jointStarLetter_flip {κ A : Type*} [InvolutiveStar A] (c : κ → A) (a : κ × Bool) :
    jointStarLetter c (flipStarIndex a) = star (jointStarLetter c a) := by
  rcases a with ⟨k, b⟩
  cases b <;> simp [jointStarLetter, flipStarIndex]

variable {κ A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def SameJointStarMoments (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ) (c : κ → A) (d : κ → B) : Prop :=
  ∀ W : List (κ × Bool), φ (wordEval (jointStarLetter c) W) = ψ (wordEval (jointStarLetter d) W)

theorem sameJointStarMoments_of_standard [DecidableEq κ]
    (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ) (c : κ → A) (d : κ → B)
    (hc : HasStandardCircularJointLaw φ c) (hd : HasStandardCircularJointLaw ψ d) :
    SameJointStarMoments φ ψ c d := by
  intro W
  change φ (circularStarWord c W) = ψ (circularStarWord d W)
  exact (hc W).trans (hd W).symm

theorem standardCircularJointLaw_one [DecidableEq κ] (φ : A →L[ℂ] ℂ) (c : κ → A)
    (hc : HasStandardCircularJointLaw φ c) : φ 1 = 1 := by
  have h := hc []
  simpa only [circularStarWord, List.map_nil, List.prod_nil, circularWickCount_nil, Nat.cast_one] using h

theorem standardCircularJointLaw_nontrivial [DecidableEq κ] (φ : A →L[ℂ] ℂ) (c : κ → A)
    (hc : HasStandardCircularJointLaw φ c) : Nontrivial A := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hφ := congrArg φ h
  rw [standardCircularJointLaw_one φ c hc, map_zero] at hφ
  exact one_ne_zero hφ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

theorem matrixPolynomial_sameStarMoments (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (c : κ → A) (d : κ → B) (hLaw : SameJointStarMoments φ ψ c d)
    (P : MatrixWordPolynomial ι (κ × Bool)) :
    SameStarMoments (matrixTraceState φ) (matrixTraceState ψ)
      (matrixWordPolynomialEval (jointStarLetter c) P) (matrixWordPolynomialEval (jointStarLetter d) P) := by
  intro W
  have h := matrixWordPolynomial_expectation_eq φ ψ (jointStarLetter c) (jointStarLetter d) hLaw
    (matrixWordPolynomialWord flipStarIndex P W)
  rw [matrixWordPolynomialEval_word _ _ (jointStarLetter_flip c),
    matrixWordPolynomialEval_word _ _ (jointStarLetter_flip d)] at h
  exact h

end EllipticLaw.Abstract
