module

public import EllipticLaw.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Real-parameter differentiation of a complex logarithmic potential kernel -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem hasDerivAt_log_norm_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) (f'/f x).re x := by
  have hn : ‖f x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hh := (hf.norm_sq.log hn).const_mul (1/2:ℝ)
  have hFun : (fun t => (1/2:ℝ)*Real.log (‖f t‖^2)) = (fun t => Real.log ‖f t‖) := by
    funext t
    rw [Real.log_pow]
    ring
  rw [hFun] at hh
  convert hh using 1
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.div_re,
    Complex.normSq_eq_norm_sq]
  ring

end EllipticLaw
