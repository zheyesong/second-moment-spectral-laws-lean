module

public import EllipticLaw.Appendix.MatrixOperatorFrobenius
public import EllipticLaw.Appendix.RegularizedHeightTrace
public import EllipticLaw.Appendix.RegularizedResolventBound

/-! # Finite Hermitization and its exact positive-height inverse -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitization (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

theorem hermitization_isHermitian (A : Matrix ι ι ℂ) : (hermitization A).IsHermitian := by
  apply Matrix.IsHermitian.fromBlocks (by simp [Matrix.IsHermitian]) rfl
  simp [Matrix.IsHermitian]

theorem matrixFrobeniusSq_conjTranspose (A : Matrix ι ι ℂ) :
    matrixFrobeniusSq Aᴴ = matrixFrobeniusSq A := by
  simp only [matrixFrobeniusSq,Matrix.conjTranspose_apply,norm_star]
  exact Finset.sum_comm

theorem hermitization_frobeniusSq (A : Matrix ι ι ℂ) :
    matrixFrobeniusSq (hermitization A) = 2*matrixFrobeniusSq A := by
  simp only [matrixFrobeniusSq,hermitization,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero,zero_pow two_ne_zero,
    Finset.sum_const_zero,zero_add,add_zero]
  change matrixFrobeniusSq A+matrixFrobeniusSq Aᴴ = 2*matrixFrobeniusSq A
  rw [matrixFrobeniusSq_conjTranspose]
  ring

def hermitizationLinear : (Matrix ι ι ℂ) →ₗ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ where
  toFun := hermitization
  map_add' A B := by
    ext i j
    cases i <;> cases j <;> simp [hermitization,Matrix.conjTranspose_add]
  map_smul' c A := by
    ext i j
    cases i <;> cases j <;> simp [hermitization,Matrix.conjTranspose_smul]

theorem regularizedGram_intertwine (A : Matrix ι ι ℂ) (η : ℝ) :
    regularizedGram Aᴴ η*A = A*regularizedGram A η := by
  simp only [regularizedGram,Matrix.conjTranspose_conjTranspose,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  noncomm_ring

theorem regularizedGram_inverse_intertwine (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    (regularizedGram Aᴴ η)⁻¹*A = A*(regularizedGram A η)⁻¹ := by
  have huB : IsUnit (regularizedGram A η).det := isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne')
  have huC : IsUnit (regularizedGram Aᴴ η).det := isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (regularizedGram_norm_det_pos Aᴴ hη).ne')
  calc
    _ = (regularizedGram Aᴴ η)⁻¹*A*(regularizedGram A η*(regularizedGram A η)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ huB,Matrix.mul_one]
    _ = (regularizedGram Aᴴ η)⁻¹*(A*regularizedGram A η)*(regularizedGram A η)⁻¹ := by noncomm_ring
    _ = (regularizedGram Aᴴ η)⁻¹*(regularizedGram Aᴴ η*A)*(regularizedGram A η)⁻¹ := by
      rw [regularizedGram_intertwine]
    _ = ((regularizedGram Aᴴ η)⁻¹*regularizedGram Aᴴ η)*A*(regularizedGram A η)⁻¹ := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ huC,Matrix.one_mul]

theorem hermitization_shift_blocks (A : Matrix ι ι ℂ) (ξ : ℂ) :
    hermitization A-ξ • 1 = Matrix.fromBlocks ((-ξ) • 1) A Aᴴ ((-ξ) • 1) := by
  ext i j
  cases i <;> cases j <;> simp [hermitization,Matrix.one_apply]

theorem hermitization_resolvent_blocks (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    hermitianResolvent (hermitization A) ((η:ℂ)*Complex.I) =
      Matrix.fromBlocks (((η:ℂ)*Complex.I) • (regularizedGram Aᴴ η)⁻¹)
        (A*(regularizedGram A η)⁻¹) ((regularizedGram A η)⁻¹*Aᴴ)
        (((η:ℂ)*Complex.I) • (regularizedGram A η)⁻¹) := by
  let B := (regularizedGram A η)⁻¹
  let C := (regularizedGram Aᴴ η)⁻¹
  let c : ℂ := (η:ℂ)*Complex.I
  have hcc : c*(-c) = (η^2:ℂ) := by dsimp [c]; ring_nf; simp
  have hcc' : (-c)*c = (η^2:ℂ) := by simpa only [mul_comm] using hcc
  have hB : B*regularizedGram A η = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne'))
  have hC : C*regularizedGram Aᴴ η = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (regularizedGram_norm_det_pos Aᴴ hη).ne'))
  have hCA : C*A = A*B := regularizedGram_inverse_intertwine A hη
  have h11 : (η^2:ℂ) • C+A*B*Aᴴ = 1 := by
    have hh := hC
    simp only [regularizedGram,Matrix.conjTranspose_conjTranspose,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one] at hh
    rw [← Matrix.mul_assoc,hCA] at hh
    simpa only [add_comm] using hh
  have h22 : B*Aᴴ*A+(η^2:ℂ) • B = 1 := by
    have hh := hB
    simp only [regularizedGram,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at hh
    simpa only [Matrix.mul_assoc] using hh
  unfold hermitianResolvent
  apply Matrix.inv_eq_left_inv
  rw [hermitization_shift_blocks,Matrix.fromBlocks_multiply]
  change Matrix.fromBlocks ((c • C)*((-c) • 1)+(A*B)*Aᴴ)
    ((c • C)*A+(A*B)*((-c) • 1))
    ((B*Aᴴ)*((-c) • 1)+(c • B)*Aᴴ)
    ((B*Aᴴ)*A+(c • B)*((-c) • 1)) = 1
  have hblocks : Matrix.fromBlocks ((c • C)*((-c) • 1)+(A*B)*Aᴴ)
      ((c • C)*A+(A*B)*((-c) • 1))
      ((B*Aᴴ)*((-c) • 1)+(c • B)*Aᴴ)
      ((B*Aᴴ)*A+(c • B)*((-c) • 1)) = Matrix.fromBlocks 1 0 0 1 := by
    congr 1
    · simpa only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,hcc,hcc'] using h11
    · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,hCA]
      simp only [neg_smul,add_neg_cancel]
    · rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
      simp only [neg_smul,neg_add_cancel]
    · simpa only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,hcc,hcc'] using h22
  rw [hblocks,Matrix.fromBlocks_one]

end EllipticLaw
