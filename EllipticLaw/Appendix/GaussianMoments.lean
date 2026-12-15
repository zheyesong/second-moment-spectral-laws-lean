module

public import EllipticLaw.Model

/-! # Reference Gaussian moments for the Section 3 comparison law -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def gaussianMomentPolynomial (v : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (gaussianMomentPolynomial v n).derivative +
      Polynomial.C v * Polynomial.X * gaussianMomentPolynomial v n

theorem gaussian_polynomial_exp_hasDerivAt (v : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => P.eval t * Real.exp (v * t ^ 2 / 2))
      ((P.derivative + Polynomial.C v * Polynomial.X * P).eval x * Real.exp (v * x ^ 2 / 2)) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2))
      ((v * x) * Real.exp (v * x ^ 2 / 2)) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul v).div_const 2).exp using 1 <;> simp only [Pi.pow_apply, id_eq]; ring
  convert P.hasDerivAt x |>.mul he using 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem iteratedDeriv_gaussian_exp (v : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) =
      (fun t => (gaussianMomentPolynomial v n).eval t * Real.exp (v * t ^ 2 / 2)) := by
  induction n with
  | zero => simp [gaussianMomentPolynomial]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (gaussian_polynomial_exp_hasDerivAt v (gaussianMomentPolynomial v n) x).deriv

theorem gaussianReal_centered_moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂gaussianReal 0 v) = (gaussianMomentPolynomial (v : ℝ) n).eval 0 := by
  have hF : mgf id (gaussianReal 0 v) = (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) := by
    simpa only [zero_mul, zero_add] using mgf_id_gaussianReal (μ := 0) (v := v)
  have hh := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v)
    (by simp only [integrableExpSet_id_gaussianReal, interior_univ, Set.mem_univ]) n
  rw [hF, iteratedDeriv_gaussian_exp] at hh
  simpa only [id_eq, Pi.pow_apply, mul_zero, zero_pow two_ne_zero, mul_zero, zero_div,
    Real.exp_zero, mul_one] using hh.symm

theorem gaussianReal_centered_secondMoment (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  rw [gaussianReal_centered_moment]
  simp [gaussianMomentPolynomial]

theorem gaussianReal_centered_thirdMoment (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) = 0 := by
  rw [gaussianReal_centered_moment]
  simp [gaussianMomentPolynomial, Polynomial.derivative_add, Polynomial.derivative_mul]

theorem gaussianReal_centered_fourthMoment (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  rw [gaussianReal_centered_moment]
  simp [gaussianMomentPolynomial, Polynomial.derivative_add, Polynomial.derivative_mul]
  ring

end EllipticLaw
