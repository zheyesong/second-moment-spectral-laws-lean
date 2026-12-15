module

public import EllipticLaw.Appendix.RegularizedResolventBound
public import EllipticLaw.Appendix.CoefficientPointwiseBounds

/-! # A dimension-sharp directional gradient bound for the regularized log determinant -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_mul_norm_square_le_frobeniusSq (C H : Matrix ι ι ℂ) :
    ‖(C * H).trace‖ ^ 2 ≤ matrixFrobeniusSq C * matrixFrobeniusSq H := by
  have he : (C * H).trace = ∑ p : ι × ι, C p.1 p.2 * H p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  have hC : coefficientEnergy (fun p : ι × ι => C p.1 p.2) = matrixFrobeniusSq C := by
    simp only [coefficientEnergy, matrixFrobeniusSq, Fintype.sum_prod_type]
  have hH : coefficientEnergy (fun p : ι × ι => H p.2 p.1) = matrixFrobeniusSq H := by
    simp only [coefficientEnergy, matrixFrobeniusSq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [he]
  simpa only [hC, hH] using!
    complex_sum_mul_norm_sq_le (fun p : ι × ι => C p.1 p.2) (fun p => H p.2 p.1)

omit [DecidableEq ι] in
theorem trace_mul_re_square_le_frobeniusSq (C H : Matrix ι ι ℂ) :
    (C * H).trace.re ^ 2 ≤ matrixFrobeniusSq C * matrixFrobeniusSq H := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (C * H).trace) 2
  simp only [sq_abs] at hh
  exact hh.trans (trace_mul_norm_square_le_frobeniusSq C H)

theorem fderiv_regularizedLogDet_trace_form (A H : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) A H =
      (((regularizedGram A η)⁻¹ * Aᴴ) * H).trace.re / Fintype.card ι := by
  let B := (regularizedGram A η)⁻¹
  have hB : B.IsHermitian := (regularizedGram_isHermitian A η).inv
  have ht : (B * (Hᴴ * A)).trace = star ((B * Aᴴ * H).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hB.eq]
    simpa only [Matrix.mul_assoc] using! Matrix.trace_mul_comm B (Hᴴ * A)
  have hr : (B * (Hᴴ * A)).trace.re = (B * (Aᴴ * H)).trace.re := by
    rw [ht]
    simp only [Complex.star_def, Complex.conj_re, Matrix.mul_assoc]
  rw [fderiv_regularizedLogDet_apply A H hη, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  change ((B * (Hᴴ * A)).trace.re + (B * (Aᴴ * H)).trace.re) /
    (2 * Fintype.card ι) = ((B * Aᴴ) * H).trace.re / Fintype.card ι
  rw [hr, Matrix.mul_assoc]
  ring

theorem fderiv_regularizedLogDet_direction_bound (A H : Matrix ι ι ℂ) [Nonempty ι]
    {η : ℝ} (hη : 0 < η) :
    ‖fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) A H‖ ^ 2 ≤
      matrixFrobeniusSq H / (4 * η ^ 2 * Fintype.card ι) := by
  let C := (regularizedGram A η)⁻¹ * Aᴴ
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hC : matrixFrobeniusSq C ≤ (Fintype.card ι : ℝ) / (4 * η ^ 2) := by
    apply (le_div_iff₀ (show (0 : ℝ) < 4 * η ^ 2 by positivity)).mpr
    simpa only [mul_comm] using! regularized_gradient_coefficient_frobenius_bound A hη
  rw [fderiv_regularizedLogDet_trace_form A H hη]
  simp only [Real.norm_eq_abs, abs_div, div_pow, sq_abs]
  calc
    _ ≤ (matrixFrobeniusSq C * matrixFrobeniusSq H) / (Fintype.card ι : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (trace_mul_re_square_le_frobeniusSq C H) (sq_nonneg _)
    _ ≤ (((Fintype.card ι : ℝ) / (4 * η ^ 2)) * matrixFrobeniusSq H) /
        (Fintype.card ι : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (matrixFrobeniusSq_nonneg H))
        (sq_nonneg _)
    _ = _ := by field_simp

end EllipticLaw
