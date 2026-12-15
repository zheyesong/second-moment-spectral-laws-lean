module

public import EllipticLaw.Appendix.RegularizedLogDet
public import EllipticLaw.Appendix.FrobeniusTrace
public import EllipticLaw.Appendix.LogSquareBounds

/-! # A dimension-normalized square bound for the regularized log determinant -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gram_eigenvalues_sum_eq_frobeniusSq (A : Matrix ι ι ℂ) :
    (∑ i, (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i) = matrixFrobeniusSq A := by
  have hh := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.trace_eq_sum_eigenvalues
  rw [Matrix.trace_mul_comm, trace_mul_conjTranspose_eq_frobeniusSq] at hh
  have hr := congrArg Complex.re hh
  simpa only [Complex.ofReal_re, Complex.re_sum] using! hr.symm

theorem regularizedLogDet_one_eq_sum (A : Matrix ι ι ℂ) :
    regularizedLogDet A 1 =
      (∑ i, Real.log (1 + (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)) /
        (2 * Fintype.card ι) := by
  unfold regularizedLogDet
  rw [regularizedGram_det_re_eq_norm, regularizedGram_norm_det_formula,
    Real.log_prod (fun i _ => (add_pos_of_nonneg_of_pos
      ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (by norm_num : (0 : ℝ) < 1 ^ 2)).ne')]
  simp only [one_pow, add_comm]

theorem regularizedLogDet_one_nonneg (A : Matrix ι ι ℂ) : 0 ≤ regularizedLogDet A 1 := by
  rw [regularizedLogDet_one_eq_sum]
  apply div_nonneg _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro i hi
  exact Real.log_nonneg (le_add_of_nonneg_right
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i))

theorem regularizedLogDet_one_square_le [Nonempty ι] (A : Matrix ι ι ℂ) :
    regularizedLogDet A 1 ^ 2 ≤ matrixFrobeniusSq A / Fintype.card ι := by
  rw [regularizedLogDet_one_eq_sum, ← gram_eigenvalues_sum_eq_frobeniusSq A]
  exact mean_half_log_one_add_square_le _
    (fun i => (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)

theorem normalized_log_det_le_regularized_one [Nonempty ι] (A : Matrix ι ι ℂ) :
    Real.log ‖A.det‖ / Fintype.card ι ≤ regularizedLogDet A 1 := by
  by_cases hz : A.det = 0
  · simpa only [hz, norm_zero, Real.log_zero, zero_div] using regularizedLogDet_one_nonneg A
  · have hh := Real.log_le_log (norm_pos_iff.mpr hz)
      (det_norm_le_exp_regularizedLogDet A (by norm_num : (0 : ℝ) < 1))
    rw [Real.log_exp] at hh
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card ι)).mpr
    simpa only [mul_comm] using! hh

theorem positive_normalized_log_det_square_le [Nonempty ι] (A : Matrix ι ι ℂ) :
    max 0 (Real.log ‖A.det‖ / Fintype.card ι) ^ 2 ≤ matrixFrobeniusSq A / Fintype.card ι := by
  have hh : max 0 (Real.log ‖A.det‖ / Fintype.card ι) ≤ regularizedLogDet A 1 :=
    max_le (regularizedLogDet_one_nonneg A) (normalized_log_det_le_regularized_one A)
  exact (pow_le_pow_left₀ (le_max_left _ _) hh 2).trans (regularizedLogDet_one_square_le A)

end EllipticLaw
