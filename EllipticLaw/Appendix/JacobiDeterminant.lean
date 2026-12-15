module

public import EllipticLaw.Appendix.RegularizedLogDet

/-! # Jacobi's determinant differential, derived from the polynomial coefficient identity -/

@[expose] public section

noncomputable section
open Matrix Polynomial
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eval_det_one_add_X_smul (B : Matrix ι ι ℂ) (t : ℂ) :
    ((1 + (Polynomial.X : ℂ[X]) • B.map Polynomial.C).det).eval t = (1 + t • B).det := by
  change (Polynomial.evalRingHom t) ((1 + (Polynomial.X : ℂ[X]) • B.map Polynomial.C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval t ((1 : Matrix ι ι ℂ[X]) i j + Polynomial.X * Polynomial.C (B i j)) =
    (1 : Matrix ι ι ℂ) i j + t * B i j
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hij : i = j <;>
    simp only [Matrix.one_apply, hij, ite_true, ite_false, Polynomial.eval_one, Polynomial.eval_zero]

theorem hasDerivAt_det_one_add_smul (B : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • B).det) B.trace 0 := by
  let p : ℂ[X] := (1 + (Polynomial.X : ℂ[X]) • B.map Polynomial.C).det
  have hh := p.hasDerivAt 0
  have hd : p.derivative.eval 0 = B.trace := Matrix.derivative_det_one_add_X_smul B
  rw [hd] at hh
  simpa only [p, eval_det_one_add_X_smul] using! hh

theorem matrix_add_smul_factor (A H : Matrix ι ι ℂ) (hA : A.det ≠ 0) (t : ℂ) :
    A + t • H = A * (1 + t • (A⁻¹ * H)) := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_nonsing_inv_cancel_left A H (isUnit_iff_ne_zero.mpr hA)]

theorem hasDerivAt_det_add_smul (A H : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => (A + t • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  have hh := (hasDerivAt_det_one_add_smul (A⁻¹ * H)).const_mul A.det
  have heq (t : ℂ) : (A + t • H).det = A.det * (1 + t • (A⁻¹ * H)).det := by
    rw [matrix_add_smul_factor A H hA, Matrix.det_mul]
  simpa only [← heq] using! hh

def traceMulLinear (B : Matrix ι ι ℂ) : (Matrix ι ι ℂ) →ₗ[ℂ] ℂ where
  toFun H := (B * H).trace
  map_add' H K := by simp only [Matrix.mul_add, Matrix.trace_add]
  map_smul' c H := by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

def jacobiDifferential (A : Matrix ι ι ℂ) : (Matrix ι ι ℂ) →L[ℂ] ℂ :=
  A.det • (traceMulLinear A⁻¹).toContinuousLinearMap

theorem jacobiDifferential_apply (A H : Matrix ι ι ℂ) :
    jacobiDifferential A H = A.det * (A⁻¹ * H).trace := rfl

theorem contDiff_matrix_determinant_complex (r : ℕ∞ω) :
    ContDiff ℂ r (fun A : Matrix ι ι ℂ => A.det) := by
  simp only [Matrix.det_apply']
  fun_prop

theorem hasFDerivAt_determinant (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    HasFDerivAt (fun B : Matrix ι ι ℂ => B.det) (jacobiDifferential A) A := by
  have hd := (contDiff_matrix_determinant_complex (ι := ι) 1).differentiable
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hf := (hd A).hasFDerivAt
  have he : fderiv ℂ (fun B : Matrix ι ι ℂ => B.det) A = jacobiDifferential A := by
    ext H
    have hl : HasDerivAt (fun t : ℂ => A + t • H) H 0 := by
      simpa only [one_smul, zero_smul, add_zero] using!
        ((hasDerivAt_id (0 : ℂ)).smul_const H).const_add A
    have hf0 : HasFDerivAt (fun B : Matrix ι ι ℂ => B.det)
        (fderiv ℂ (fun B : Matrix ι ι ℂ => B.det) A) (A + (0 : ℂ) • H) := by
      simpa only [zero_smul, add_zero] using! hf
    have hc := hf0.comp_hasDerivAt 0 hl
    have ht := hasDerivAt_det_add_smul A H hA
    simpa only [jacobiDifferential_apply] using! hc.unique ht
  rw [he] at hf
  exact hf

end EllipticLaw
