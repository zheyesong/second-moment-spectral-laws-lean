module

public import EllipticLaw.Section4.FockPencilResolvent
public import EllipticLaw.Section4.HermitizedProfileCovariance
public import EllipticLaw.Section4.FockWordOperators
public import Mathlib.Data.Matrix.Block

/-! # The concrete Hermitized profile resolvent satisfies the matrix Dyson equation -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitizedDiagonalField (d : ι → ℂ) : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ :=
  Matrix.fromBlocks 0 (Matrix.diagonal d) (Matrix.diagonal d).conjTranspose 0

theorem hermitizedDiagonalField_selfAdjoint (d : ι → ℂ) :
    (hermitizedDiagonalField d).conjTranspose = hermitizedDiagonalField d := by
  simp only [hermitizedDiagonalField, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]

theorem hermitizedCreationCoefficient_flip (S : Profile ι) (e : (ι × ι) × Bool) :
    hermitizedCreationCoefficient S (flipFockLetter e) = (hermitizedCreationCoefficient S e).conjTranspose := by
  rcases e with ⟨⟨i,j⟩,b⟩
  cases b <;> simp [hermitizedCreationCoefficient, flipFockLetter,
    Matrix.conjTranspose_single, Complex.star_def]

theorem hermitizedCreationCoefficient_reverse_selfEnergy (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) :
    (∑ c : (ι × ι) × Bool, (hermitizedCreationCoefficient S c).conjTranspose * M * hermitizedCreationCoefficient S c) =
      hermitizedProfileSelfEnergy S M := by
  let e : ((ι × ι) × Bool) ≃ ((ι × ι) × Bool) :=
    { toFun := flipFockLetter
      invFun := flipFockLetter
      left_inv := flipFockLetter_involutive
      right_inv := flipFockLetter_involutive }
  calc
    _ = ∑ c : (ι × ι) × Bool, hermitizedCreationCoefficient S (e c) * M *
        (hermitizedCreationCoefficient S (e c)).conjTranspose := by
      apply Finset.sum_congr rfl
      intro c _
      change _ = hermitizedCreationCoefficient S (flipFockLetter c) * M *
        (hermitizedCreationCoefficient S (flipFockLetter c)).conjTranspose
      rw [hermitizedCreationCoefficient_flip, Matrix.conjTranspose_conjTranspose]
    _ = ∑ c : (ι × ι) × Bool, hermitizedCreationCoefficient S c * M *
        (hermitizedCreationCoefficient S c).conjTranspose :=
      e.sum_comp (fun c => hermitizedCreationCoefficient S c * M * (hermitizedCreationCoefficient S c).conjTranspose)
    _ = _ := hermitizedCreationCoefficient_selfEnergy S hS M

def hermitizedFockResolvent (S : Profile ι) (d : ι → ℂ) (η : ℝ) :
    FockOperatorMatrix (HermitizedSite ι) ((ι × ι) × Bool) :=
  Ring.inverse (fockLinearPencil (hermitizedDiagonalField d - (Complex.I * η) • 1)
    (hermitizedCreationCoefficient S))

def hermitizedFockGreenMatrix (S : Profile ι) (d : ι → ℂ) (η : ℝ) :
    Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ :=
  fockMatrixExpectation (hermitizedFockResolvent S d η)

/-- No Green-function equation is assumed. The matrix is the vacuum expectation
of the actual bounded Hermitized Fock inverse. -/
theorem hermitizedFockGreenMatrix_dyson (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η) :
    (hermitizedDiagonalField d - (Complex.I * η) • 1 -
      hermitizedProfileSelfEnergy S (hermitizedFockGreenMatrix S d η)) *
        hermitizedFockGreenMatrix S d η = 1 := by
  have h := fockLinearPencil_positive_height_resolvent_dyson (hermitizedDiagonalField d)
    (hermitizedCreationCoefficient S) (hermitizedDiagonalField_selfAdjoint d) hη
  change (hermitizedDiagonalField d - (Complex.I * η) • 1 -
    ∑ c : (ι × ι) × Bool, (hermitizedCreationCoefficient S c).conjTranspose *
      hermitizedFockGreenMatrix S d η * hermitizedCreationCoefficient S c) *
        hermitizedFockGreenMatrix S d η = 1 at h
  rwa [hermitizedCreationCoefficient_reverse_selfEnergy S hS] at h

end EllipticLaw.Section4
