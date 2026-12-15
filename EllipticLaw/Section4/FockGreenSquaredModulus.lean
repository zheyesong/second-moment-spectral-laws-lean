module

public import EllipticLaw.Section4.FockProfileOperatorEmbedding
public import EllipticLaw.Section4.PositiveScalarShiftUnit
public import EllipticLaw.Section4.FockPositiveDysonIdentification

/-! # The actual Green diagonal is the squared-modulus inverse state -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockProfileOperatorEmbedding_real_smul (r : ℝ) (X : FockProfileMatrixAlgebra ι) :
    fockProfileOperatorEmbedding (r • X) = r • fockProfileOperatorEmbedding X := by
  apply CStarMatrix.ext
  intro i j
  rfl

theorem fockProfileOperatorEmbedding_regularization (Y : FockProfileMatrixAlgebra ι) (η : ℝ) :
    fockProfileOperatorEmbedding (Y * star Y + (η^2) • 1) =
      fockProfileOperatorEmbedding Y * star (fockProfileOperatorEmbedding Y) + (η^2) • 1 := by
  rw [map_add, map_mul, map_star, fockProfileOperatorEmbedding_real_smul, map_one]

theorem hermitizedFockGreenMatrix_squaredModulus (S : Profile ι) (d : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (i j : ι) :
    hermitizedFockGreenMatrix S d η (Sum.inl i) (Sum.inl j) =
      (Complex.I * η) * fockCircularCStarState (ι × ι)
        (Ring.inverse (fockDeformedMatrix S d * star (fockDeformedMatrix S d) + (η^2) • 1) i j) := by
  let Y := fockDeformedMatrix S d
  let T := fockProfileOperatorEmbedding Y
  have hQ : IsUnit (Y * star Y + (η^2) • 1) :=
    positive_scalar_shift_isUnit (mul_star_self_nonneg Y) (sq_pos_of_pos hη)
  have hQ' : IsUnit (star Y * Y + (η^2) • 1) :=
    positive_scalar_shift_isUnit (star_mul_self_nonneg Y) (sq_pos_of_pos hη)
  have hTQ : IsUnit (T * star T + (η^2) • 1) := by
    have h := hQ.map (fockProfileOperatorEmbedding (ι := ι))
    rwa [fockProfileOperatorEmbedding_regularization] at h
  have hTQ' : IsUnit (star T * T + (η^2) • 1) := by
    have h := hQ'.map (fockProfileOperatorEmbedding (ι := ι))
    rw [map_add, map_mul, map_star, fockProfileOperatorEmbedding_real_smul, map_one] at h
    exact h
  have hK : IsUnit (cstarHermitization T - algebraMap ℂ _ (Complex.I * η)) :=
    isUnit_selfAdjoint_sub_nonreal (cstarHermitization T) (cstarHermitization_selfAdjoint T)
      (by simpa using hη.ne')
  have hInv : Ring.inverse (T * star T + (η^2) • 1) =
      fockProfileOperatorEmbedding (Ring.inverse (Y * star Y + (η^2) • 1)) := by
    have h := hQ.map_ringInverse (fockProfileOperatorEmbedding (ι := ι))
    rw [fockProfileOperatorEmbedding_regularization] at h
    exact h.symm
  change fockVacuumState (Ring.inverse (fockLinearPencil
    (hermitizedDiagonalField d - (Complex.I * η) • 1) (hermitizedCreationCoefficient S))
      (Sum.inl i) (Sum.inl j)) = _
  rw [fockLinearPencil_scalar_shift, hermitizedFockPencil_eq_profile_hermitization]
  change fockVacuumState (Ring.inverse (cstarHermitization T - algebraMap ℂ _ (Complex.I * η))
      (Sum.inl i) (Sum.inl j)) = _
  rw [cstarHermitization_inverse_left_entry T η hK hTQ hTQ', hInv, map_smul, smul_eq_mul]
  rfl

theorem fockSquaredModulusInverse_diagonal_eq_canonical (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η) (i : ι) :
    η * (fockCircularCStarState (ι × ι)
      (Ring.inverse (fockDeformedMatrix S d * star (fockDeformedMatrix S d) + (η^2) • 1) i i)).re =
      (canonicalPositiveDysonSolution S (fun j => Complex.normSq (d j)) hS
        (fun j => Complex.normSq_nonneg _) hη).u i := by
  have h := hermitizedFockGreenMatrix_squaredModulus S d hη i i
  rw [hermitizedFockGreenMatrix_left_eq_canonical S hS d hη] at h
  have hi := congrArg Complex.im h
  simpa only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, one_mul] using hi.symm

end EllipticLaw.Section4
