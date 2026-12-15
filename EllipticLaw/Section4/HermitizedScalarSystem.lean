module

public import EllipticLaw.Section4.PositiveDysonEquations
public import Mathlib.Analysis.Complex.Norm

/-! # Elimination of a scalar Hermitized two-by-two system -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem hermitized_scalar_system_im (d x y : ℂ) (g l : ℝ)
    (hden : 0 < Complex.normSq d + g * l)
    (h₁ : (-(Complex.I * g)) * x + d * y = 1)
    (h₂ : star d * x + (-(Complex.I * l)) * y = 0) :
    x.im = l / (Complex.normSq d + g * l) := by
  apply (eq_div_iff hden.ne').mpr
  have h₁r := congrArg Complex.re h₁
  have h₂r := congrArg Complex.re h₂
  have h₂i := congrArg Complex.im h₂
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_im,
    Complex.mul_im, Complex.one_re, Complex.zero_re, Complex.zero_im] at h₁r h₂r h₂i
  simp only [Complex.normSq_apply]
  linear_combination l * h₁r + d.im * h₂r + d.re * h₂i

end EllipticLaw.Section4
