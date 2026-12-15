module

public import EllipticLaw.Appendix.RegularizedLogDetDifferential
public import EllipticLaw.Appendix.FrobeniusTrace

/-! # The sharp Frobenius bound for the regularized determinant gradient coefficient

A completed square gives 4 eta^2 ||(A* A + eta^2 I)^{-1} A*||_F^2 <= N.
The proof includes singular A and does not assume a bound on its operator norm.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedGram_isHermitian (A : Matrix ι ι ℂ) (η : ℝ) :
    (regularizedGram A η).IsHermitian := by
  simp [Matrix.IsHermitian, regularizedGram]

theorem regularized_gradient_coefficient_gram (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    let G := regularizedGram A η
    let C := G⁻¹ * Aᴴ
    C * Cᴴ = G⁻¹ - (η ^ 2 : ℂ) • (G⁻¹ * G⁻¹) := by
  intro G C
  have hB : (G⁻¹).IsHermitian := (regularizedGram_isHermitian A η).inv
  have hnonzero : G.det ≠ 0 := norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne'
  have hBG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hnonzero)
  have hA : Aᴴ * A = G - (η ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    dsimp only [G, regularizedGram]
    abel
  calc
    C * Cᴴ = G⁻¹ * (Aᴴ * A) * G⁻¹ := by
      dsimp only [C]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.eq]
      noncomm_ring
    _ = G⁻¹ * (G - (η ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) * G⁻¹ := by rw [hA]
    _ = _ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hBG, Matrix.one_mul]

theorem regularized_gradient_coefficient_frobenius_bound (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) :
    4 * η ^ 2 * matrixFrobeniusSq ((regularizedGram A η)⁻¹ * Aᴴ) ≤ Fintype.card ι := by
  let G := regularizedGram A η
  let B := G⁻¹
  let C := B * Aᴴ
  let Q : Matrix ι ι ℂ := 1 - (2 * η ^ 2 : ℂ) • B
  have hB : B.IsHermitian := (regularizedGram_isHermitian A η).inv
  have hC : C * Cᴴ = B - (η ^ 2 : ℂ) • (B * B) :=
    regularized_gradient_coefficient_gram A hη
  have hsq : Q * Qᴴ = 1 - (4 * η ^ 2 : ℂ) • (C * Cᴴ) := by
    rw [hC]
    dsimp only [Q]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hB.eq, star_mul, star_pow, star_ofNat, Complex.star_def, Complex.conj_ofReal,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  have ht := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) hsq
  rw [trace_mul_conjTranspose_eq_frobeniusSq, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, trace_mul_conjTranspose_eq_frobeniusSq] at ht
  norm_num [smul_eq_mul, Complex.mul_re, pow_two] at ht
  have hQ := matrixFrobeniusSq_nonneg Q
  change 4 * η ^ 2 * matrixFrobeniusSq C ≤ Fintype.card ι
  nlinarith

end EllipticLaw
