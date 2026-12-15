module

public import EllipticLaw.Appendix.RegularizedGramDeterminant

/-! # A smooth concrete regularized logarithmic determinant -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedGram_det_eq_ofReal_norm (A : Matrix ι ι ℂ) (η : ℝ) :
    (regularizedGram A η).det = (‖(regularizedGram A η).det‖ : ℂ) := by
  rw [regularizedGram_norm_det_formula]
  unfold regularizedGram
  rw [← Complex.ofReal_pow, hermitian_shift_det_formula _
    (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian]
  simp only [Complex.ofReal_prod]

theorem regularizedGram_det_re_eq_norm (A : Matrix ι ι ℂ) (η : ℝ) :
    (regularizedGram A η).det.re = ‖(regularizedGram A η).det‖ := by
  have hh := congrArg Complex.re (regularizedGram_det_eq_ofReal_norm A η)
  simpa only [Complex.ofReal_re] using! hh

theorem regularizedGram_det_re_pos (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    0 < (regularizedGram A η).det.re := by
  rw [regularizedGram_det_re_eq_norm]
  exact regularizedGram_norm_det_pos A hη

def regularizedLogDet (A : Matrix ι ι ℂ) (η : ℝ) : ℝ :=
  Real.log (regularizedGram A η).det.re / (2 * Fintype.card ι)

theorem contDiff_matrix_determinant (r : ℕ∞ω) :
    ContDiff ℝ r (fun A : Matrix ι ι ℂ => A.det) := by
  simp only [Matrix.det_apply']
  fun_prop

theorem contDiff_regularizedGram (r : ℕ∞ω) (η : ℝ) :
    ContDiff ℝ r (fun A : Matrix ι ι ℂ => regularizedGram A η) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  unfold regularizedGram
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply]
  apply ContDiff.add
  · apply ContDiff.sum
    intro k _
    have hp : ContDiff ℝ r (fun A : Matrix ι ι ℂ => A k i) := by fun_prop
    have hc : ContDiff ℝ r (fun A : Matrix ι ι ℂ => star (A k i)) :=
      Complex.conjCLE.contDiff.comp hp
    exact hc.mul (by fun_prop)
  · exact contDiff_const

theorem contDiff_regularizedLogDet (r : ℕ∞ω) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ r (fun A : Matrix ι ι ℂ => regularizedLogDet A η) := by
  have hd := (contDiff_matrix_determinant (ι := ι) r).comp (contDiff_regularizedGram r η)
  have hr : ContDiff ℝ r (fun A : Matrix ι ι ℂ => (regularizedGram A η).det.re) :=
    Complex.reCLM.contDiff.comp hd
  exact (hr.log (fun A => (regularizedGram_det_re_pos A hη).ne')).div_const _

theorem exp_regularizedLogDet_square (A : Matrix ι ι ℂ) [Nonempty ι]
    {η : ℝ} (hη : 0 < η) :
    Real.exp ((Fintype.card ι : ℝ) * regularizedLogDet A η) ^ 2 =
      (regularizedGram A η).det.re := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pow_two, ← Real.exp_add]
  convert Real.exp_log (regularizedGram_det_re_pos A hη) using 1
  congr 1
  unfold regularizedLogDet
  field_simp
  ring

theorem det_norm_le_exp_regularizedLogDet (A : Matrix ι ι ℂ) [Nonempty ι]
    {η : ℝ} (hη : 0 < η) :
    ‖A.det‖ ≤ Real.exp ((Fintype.card ι : ℝ) * regularizedLogDet A η) := by
  have hbound := det_norm_square_le_regularizedGram_det A η
  rw [← regularizedGram_det_re_eq_norm, ← exp_regularizedLogDet_square A hη] at hbound
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hbound

end EllipticLaw
