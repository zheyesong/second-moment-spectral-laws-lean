module

public import EllipticLaw.Section4.FockPencilSchur
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # The actual nonreal Fock resolvent and its matrix Dyson equation -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {α : Type*} [DecidableEq α]

instance fockOperator_order : PartialOrder (WordFockSpace α →L[ℂ] WordFockSpace α) :=
  CStarAlgebra.spectralOrder _

instance fockOperator_starOrderedRing : StarOrderedRing (WordFockSpace α →L[ℂ] WordFockSpace α) :=
  CStarAlgebra.spectralOrderedRing _

/-- Nonreal shifts of self-adjoint C-star operators are genuinely invertible. -/
theorem isUnit_selfAdjoint_sub_nonreal {A : Type*} [CStarAlgebra A]
    (X : A) (hX : IsSelfAdjoint X) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (X - algebraMap ℂ A z) := by
  have hNot : z ∉ spectrum ℂ X := fun h => hz (hX.im_eq_zero_of_mem_spectrum h)
  have hUnit := (spectrum.notMem_iff.mp hNot).neg
  simpa only [neg_sub] using hUnit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalarMatrixTensor_sub_left {A : Type*} [Ring A] [Algebra ℂ A]
    (M N : Matrix ι ι ℂ) (a : A) :
    scalarMatrixTensor (M - N) a = scalarMatrixTensor M a - scalarMatrixTensor N a := by
  apply CStarMatrix.ext
  intro i j
  exact sub_smul (M i j) (N i j) a

variable [Fintype α]

theorem fockLinearPencil_scalar_shift (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (z : ℂ) :
    fockLinearPencil (D - z • 1) B =
      fockLinearPencil D B - algebraMap ℂ (FockOperatorMatrix ι α) z := by
  have hScalar : scalarMatrixTensor (z • (1 : Matrix ι ι ℂ))
      (1 : WordFockSpace α →L[ℂ] WordFockSpace α) = algebraMap ℂ (FockOperatorMatrix ι α) z := by
    have h := (scalarMatrixEmbedding (ι := ι) (A := WordFockSpace α →L[ℂ] WordFockSpace α)).commutes z
    change scalarMatrixTensor (algebraMap ℂ (Matrix ι ι ℂ) z) (1 : WordFockSpace α →L[ℂ] WordFockSpace α) = _ at h
    simpa only [Algebra.algebraMap_eq_smul_one] using h
  unfold fockLinearPencil
  rw [scalarMatrixTensor_sub_left, hScalar]
  noncomm_ring

theorem fockLinearPencil_nonreal_isUnit (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (hD : D.conjTranspose = D) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (fockLinearPencil (D - z • 1) B) := by
  rw [fockLinearPencil_scalar_shift]
  exact isUnit_selfAdjoint_sub_nonreal (fockLinearPencil D B) (fockLinearPencil_star D B hD) hz

/-- The Dyson equation is proved for the vacuum expectation of the literal bounded
operator inverse, at every nonreal spectral parameter. -/
theorem fockLinearPencil_nonreal_resolvent_dyson (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (hD : D.conjTranspose = D) {z : ℂ} (hz : z.im ≠ 0) :
    let G := fockMatrixExpectation (Ring.inverse (fockLinearPencil (D - z • 1) B))
    (D - z • 1 - ∑ c : α, (B c).conjTranspose * G * B c) * G = 1 :=
  fockLinearPencil_ringInverse_dyson (D - z • 1) B (fockLinearPencil_nonreal_isUnit D B hD hz)

theorem fockLinearPencil_positive_height_resolvent_dyson (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (hD : D.conjTranspose = D) {η : ℝ} (hη : 0 < η) :
    let G := fockMatrixExpectation (Ring.inverse (fockLinearPencil (D - (Complex.I * η) • 1) B))
    (D - (Complex.I * η) • 1 - ∑ c : α, (B c).conjTranspose * G * B c) * G = 1 := by
  apply fockLinearPencil_nonreal_resolvent_dyson D B hD
  simpa using hη.ne'

end EllipticLaw.Section4
