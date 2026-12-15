module

public import EllipticLaw.Appendix.JacobiDeterminant

/-! # The real differential of the concrete regularized log determinant -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedGram_add_real_smul (A H : Matrix ι ι ℂ) (η t : ℝ) :
    regularizedGram (A + t • H) η = regularizedGram A η +
      t • (Hᴴ * A + Aᴴ * H) + t ^ 2 • (Hᴴ * H) := by
  simp only [regularizedGram, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

theorem hasDerivAt_regularizedGram_line (A H : Matrix ι ι ℂ) (η : ℝ) :
    HasDerivAt (fun t : ℝ => regularizedGram (A + t • H) η) (Hᴴ * A + Aᴴ * H) 0 := by
  have hlin := ((hasDerivAt_id (0 : ℝ)).smul_const (Hᴴ * A + Aᴴ * H))
  have hquad := (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (Hᴴ * H))
  have hh := ((hasDerivAt_const (0 : ℝ) (regularizedGram A η)).add hlin).add hquad
  simpa [regularizedGram_add_real_smul, Pi.add_apply, Pi.pow_apply] using! hh

theorem hasDerivAt_regularizedLogDet_line (A H : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun t : ℝ => regularizedLogDet (A + t • H) η)
      (((regularizedGram A η)⁻¹ * (Hᴴ * A + Aᴴ * H)).trace.re / (2 * Fintype.card ι)) 0 := by
  have hnonzero : (regularizedGram A η).det ≠ 0 :=
    norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne'
  have hd := (hasFDerivAt_determinant (regularizedGram A η) hnonzero).restrictScalars ℝ
  have hc := hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_regularizedGram_line A H η)
    (by simp only [zero_smul, add_zero])
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have hpos : (regularizedGram (A + (0 : ℝ) • H) η).det.re ≠ 0 := by
    simpa only [zero_smul, add_zero] using! (regularizedGram_det_re_pos A hη).ne'
  have hl := (hr.log hpos).div_const (2 * Fintype.card ι : ℝ)
  have hcoef :
      ((regularizedGram A η).det * ((regularizedGram A η)⁻¹ * (Hᴴ * A + Aᴴ * H)).trace).re /
        (regularizedGram A η).det.re = ((regularizedGram A η)⁻¹ * (Hᴴ * A + Aᴴ * H)).trace.re := by
    rw [regularizedGram_det_eq_ofReal_norm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_mul, sub_zero]
    exact mul_div_cancel_left₀ _ (regularizedGram_norm_det_pos A hη).ne'
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    jacobiDifferential_apply, Complex.reCLM_apply, zero_smul, add_zero, hcoef,
    regularizedLogDet] using! hl

theorem fderiv_regularizedLogDet_apply (A H : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    fderiv ℝ (fun B : Matrix ι ι ℂ => regularizedLogDet B η) A H =
      ((regularizedGram A η)⁻¹ * (Hᴴ * A + Aᴴ * H)).trace.re / (2 * Fintype.card ι) := by
  have hf := ((contDiff_regularizedLogDet (ι := ι) 1 hη).differentiable (by norm_num) A).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A
  have hc := hf.comp_hasDerivAt_of_eq 0 hl (by simp only [zero_smul, add_zero])
  exact hc.unique (hasDerivAt_regularizedLogDet_line A H hη)

end EllipticLaw
