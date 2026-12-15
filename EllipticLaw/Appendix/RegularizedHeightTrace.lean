module

public import EllipticLaw.Appendix.RegularizedLogDetDifferential
public import EllipticLaw.Appendix.RegularizedLogDetUpper

/-! # Exact finite-matrix height differentiation

The derivative of the regularized logarithmic determinant is the normalized
Gram resolvent trace, equivalently the average of the positive singular-value
kernels `η/(λ+η²)`.
-/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def regularizedHeightTrace (A : Matrix ι ι ℂ) (η : ℝ) : ℝ :=
  (η/Fintype.card ι)*((regularizedGram A η)⁻¹).trace.re

theorem hasDerivAt_regularizedGram_height (A : Matrix ι ι ℂ) (η : ℝ) :
    HasDerivAt (regularizedGram A) ((2*η:ℝ) • (1 : Matrix ι ι ℂ)) η := by
  have hh := (((hasDerivAt_id η).pow 2).smul_const (1 : Matrix ι ι ℂ)).const_add (Aᴴ*A)
  have heq : regularizedGram A = (fun t : ℝ => Aᴴ*A+t^2 • (1 : Matrix ι ι ℂ)) := by
    funext t
    ext i j
    simp [regularizedGram, Complex.real_smul, Matrix.smul_apply, Complex.ofReal_pow]
  rw [heq]
  simpa only [Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,mul_one,Nat.cast_ofNat] using! hh

theorem hasDerivAt_regularizedLogDet_height (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (regularizedLogDet A) (regularizedHeightTrace A η) η := by
  have hnonzero : (regularizedGram A η).det ≠ 0 :=
    norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne'
  have hd := (hasFDerivAt_determinant (regularizedGram A η) hnonzero).restrictScalars ℝ
  have hc := hd.comp_hasDerivAt η (hasDerivAt_regularizedGram_height A η)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η hc
  have hl := (hr.log (regularizedGram_det_re_pos A hη).ne').div_const (2*Fintype.card ι:ℝ)
  have hcoef :
      ((regularizedGram A η).det * ((regularizedGram A η)⁻¹ * ((2*η:ℝ) • 1)).trace).re /
        (regularizedGram A η).det.re =
      ((regularizedGram A η)⁻¹ * ((2*η:ℝ) • 1)).trace.re := by
    rw [regularizedGram_det_eq_ofReal_norm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_mul, sub_zero]
    exact mul_div_cancel_left₀ _ (regularizedGram_norm_det_pos A hη).ne'
  have htrace : ((regularizedGram A η)⁻¹ * ((2*η:ℝ) • 1)).trace.re =
      (2*η)*((regularizedGram A η)⁻¹).trace.re := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hfinal : ((2*η)*((regularizedGram A η)⁻¹).trace.re)/(2*Fintype.card ι:ℝ) =
      regularizedHeightTrace A η := by
    unfold regularizedHeightTrace
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    jacobiDifferential_apply, Complex.reCLM_apply, hcoef, htrace, hfinal,
    regularizedLogDet] using! hl

theorem regularizedLogDet_eq_eigenvalue_sum (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    regularizedLogDet A η =
      (∑ i, Real.log ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i+η^2)) /
        (2*Fintype.card ι) := by
  unfold regularizedLogDet
  rw [regularizedGram_det_re_eq_norm, regularizedGram_norm_det_formula,
    Real.log_prod (fun i _ => (add_pos_of_nonneg_of_pos
      ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (sq_pos_of_pos hη)).ne')]

theorem regularizedHeightTrace_eq_eigenvalue_sum (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    regularizedHeightTrace A η =
      (∑ i, η/((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i+η^2)) /
        Fintype.card ι := by
  let lam := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues
  have hs := HasDerivAt.sum (u := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    (((hasDerivAt_id η).pow 2).const_add (lam i)).log
      (add_pos_of_nonneg_of_pos ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)
        (sq_pos_of_pos hη)).ne')
  have hh := hs.div_const (2*Fintype.card ι:ℝ)
  have heq : regularizedLogDet A =ᶠ[nhds η]
      (fun t => (∑ i, Real.log (lam i+t^2))/(2*Fintype.card ι)) := by
    filter_upwards [lt_mem_nhds hη] with t ht
    exact regularizedLogDet_eq_eigenvalue_sum A ht
  have hsum : (∑ i, (2*η)/(lam i+η^2)) = 2*(∑ i, η/(lam i+η^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hc : (∑ i, (2*η)/(lam i+η^2))/(2*Fintype.card ι:ℝ) =
      (∑ i, η/(lam i+η^2))/Fintype.card ι := by
    rw [hsum]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  have hh' : HasDerivAt (fun t => (∑ i, Real.log (lam i+t^2))/(2*Fintype.card ι))
      ((∑ i, (2*η)/(lam i+η^2))/(2*Fintype.card ι:ℝ)) η := by
    simpa only [Finset.sum_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat] using! hh
  have hd := hh'.congr_of_eventuallyEq heq
  exact (hasDerivAt_regularizedLogDet_height A hη).unique (by simpa only [hc] using! hd)

theorem regularizedHeightTrace_nonneg (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    0 ≤ regularizedHeightTrace A η := by
  rw [regularizedHeightTrace_eq_eigenvalue_sum A hη]
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun i _ => div_nonneg hη.le (add_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (sq_nonneg _)))

theorem regularizedHeightTrace_le_inv_height [Nonempty ι] (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) : regularizedHeightTrace A η ≤ 1/η := by
  have hN : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [regularizedHeightTrace_eq_eigenvalue_sum A hη]
  apply (div_le_iff₀ hN).mpr
  have hh : (∑ i, η/((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i+η^2)) ≤
      ∑ _i : ι, 1/η := by
    apply Finset.sum_le_sum
    intro i _
    apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos
      ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (sq_pos_of_pos hη)) hη).mpr
    nlinarith [(Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hh

end EllipticLaw
