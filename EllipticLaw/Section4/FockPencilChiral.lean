module

public import EllipticLaw.Section4.ChiralResolvent
public import EllipticLaw.Section4.HermitizedChiralMatrix
public import EllipticLaw.Section4.FockExpectationCovariance

/-! # Chiral symmetry of the actual Hermitized Fock Green matrix -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem scalarMatrixTensor_neg_left {A : Type*} [Ring A] [Algebra ℂ A]
    (M : Matrix ι ι ℂ) (a : A) : scalarMatrixTensor (-M) a = -scalarMatrixTensor M a := by
  apply CStarMatrix.ext
  intro i j
  exact neg_smul (M i j) a

theorem fockLinearPencil_constant_sandwich (J D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) :
    scalarMatrixTensor J 1 * fockLinearPencil D B * scalarMatrixTensor J 1 =
      scalarMatrixTensor (J * D * J) 1 + ∑ c,
        (scalarMatrixTensor (J * B c * J) (fockCreation c) +
          scalarMatrixTensor (J * (B c).conjTranspose * J) (ContinuousLinearMap.adjoint (fockCreation c))) := by
  simp only [fockLinearPencil, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    scalarMatrixTensor_mul, one_mul, mul_one]

theorem hermitizedFockPencil_chiral (S : Profile ι) (d : ι → ℂ) :
    scalarMatrixTensor hermitizedGrading 1 * fockLinearPencil (hermitizedDiagonalField d)
      (hermitizedCreationCoefficient S) * scalarMatrixTensor hermitizedGrading 1 =
        -fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) := by
  rw [fockLinearPencil_constant_sandwich, hermitizedGrading_field]
  have hStar (c : (ι × ι) × Bool) :
      hermitizedGrading * (hermitizedCreationCoefficient S c).conjTranspose * hermitizedGrading =
        -(hermitizedCreationCoefficient S c).conjTranspose := by
    rw [← hermitizedCreationCoefficient_flip]
    exact hermitizedGrading_coefficient S _
  simp only [hermitizedGrading_coefficient, hStar, scalarMatrixTensor_neg_left,
    ← neg_add, Finset.sum_neg_distrib, fockLinearPencil]

theorem hermitizedFockResolvent_chiral {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (S : Profile κ) (d : κ → ℂ) {η : ℝ} (hη : 0 < η) :
    scalarMatrixTensor hermitizedGrading 1 * hermitizedFockResolvent S d η *
        scalarMatrixTensor hermitizedGrading 1 = -star (hermitizedFockResolvent S d η) := by
  have hJ : (scalarMatrixTensor (hermitizedGrading (ι := κ)) 1 :
      FockOperatorMatrix (HermitizedSite κ) ((κ × κ) × Bool)) * scalarMatrixTensor hermitizedGrading 1 = 1 := by
    rw [scalarMatrixTensor_mul, hermitizedGrading_mul_self, one_mul, scalarMatrixTensor_one_one]
  have h := chiral_resolvent_adjoint
    (fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S))
    (scalarMatrixTensor hermitizedGrading 1)
    (fockLinearPencil_star _ _ (hermitizedDiagonalField_selfAdjoint d)) hJ
    (hermitizedFockPencil_chiral S d) hη
  rw [← fockLinearPencil_scalar_shift] at h
  exact h

theorem hermitizedFockGreenMatrix_chiral {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (S : Profile κ) (d : κ → ℂ) {η : ℝ} (hη : 0 < η) :
    hermitizedGrading * hermitizedFockGreenMatrix S d η * hermitizedGrading =
      -(hermitizedFockGreenMatrix S d η).conjTranspose := by
  have h := congrArg fockMatrixExpectation (hermitizedFockResolvent_chiral S d hη)
  simpa only [fockMatrixExpectation_constant_sandwich, fockMatrixExpectation_neg,
    fockMatrixExpectation_star, hermitizedFockGreenMatrix] using h

theorem hermitizedFockGreenMatrix_diag_re_zero {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (S : Profile κ) (d : κ → ℂ) {η : ℝ} (hη : 0 < η) (u : HermitizedSite κ) :
    (hermitizedFockGreenMatrix S d η u u).re = 0 := by
  have h := congrArg (fun M : Matrix (HermitizedSite κ) (HermitizedSite κ) ℂ => M u u)
    (hermitizedFockGreenMatrix_chiral S d hη)
  rw [hermitizedGrading_sandwich_apply] at h
  have hSign : hermitizedSign u * hermitizedFockGreenMatrix S d η u u * hermitizedSign u =
      hermitizedFockGreenMatrix S d η u u := by
    rw [mul_assoc, mul_comm (hermitizedFockGreenMatrix S d η u u), ← mul_assoc,
      hermitizedSign_sq, one_mul]
  rw [hSign] at h
  have hr := congrArg Complex.re h
  simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.neg_re, Complex.conj_re] at hr
  linarith

end EllipticLaw.Section4
