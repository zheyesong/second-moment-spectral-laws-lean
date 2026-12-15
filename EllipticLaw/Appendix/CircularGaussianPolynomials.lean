module

public import EllipticLaw.Appendix.GaussianCoordinatePolynomials
public import EllipticLaw.Appendix.CoordinateLinearForms

/-! # Polynomial moments of one normalized circular complex Gaussian -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def circularGaussianLabel : Coordinates 2 →ₗ[ℝ] ℂ := coordinateFormLinearMap ![1, Complex.I]

def circularGaussianPolynomial : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1

def circularNormPolynomial : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2

theorem circularGaussianLabel_apply (x : Coordinates 2) :
    circularGaussianLabel x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by
  simp [circularGaussianLabel, coordinateFormLinearMap, coordinateLinearForm, Fin.sum_univ_two]

theorem circularGaussianPolynomial_eval (x : Coordinates 2) :
    coordinatePolynomialEval circularGaussianPolynomial x = circularGaussianLabel x := by
  simp [coordinatePolynomialEval, realPolynomialEval, circularGaussianPolynomial, circularGaussianLabel_apply]

theorem circularGaussianLabel_faithful : Function.Injective circularGaussianLabel := by
  intro x y h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [circularGaussianLabel_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero] at hre him
  ext i
  fin_cases i
  · exact hre
  · exact him

theorem circularGaussianLabel_norm_sq (x : Coordinates 2) :
    ‖circularGaussianLabel x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simp only [circularGaussianLabel_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem circularNormPolynomial_eval (x : Coordinates 2) :
    coordinatePolynomialEval circularNormPolynomial x = ((‖circularGaussianLabel x‖ ^ 2 : ℝ) : ℂ) := by
  simp [coordinatePolynomialEval, realPolynomialEval, circularNormPolynomial, circularGaussianLabel_norm_sq]

theorem circularGaussianPolynomial_integral :
    gaussianPolynomialIntegral 2 (1 / 2) circularGaussianPolynomial = 0 := by
  have h0 := gaussianPolynomialIntegral_leftPower (1 / 2) 1
  have h1 := gaussianPolynomialIntegral_rightPower (1 / 2) 1
  simp only [pow_one] at h0 h1
  have he : circularGaussianPolynomial = MvPolynomial.X 0 + Complex.I • MvPolynomial.X 1 := by
    simp only [circularGaussianPolynomial, MvPolynomial.smul_eq_C_mul]
  rw [he, map_add, map_smul, h0, h1]
  norm_num [gaussianMomentPolynomial]

theorem circularNormPolynomial_integral :
    gaussianPolynomialIntegral 2 (1 / 2) circularNormPolynomial = 1 := by
  rw [circularNormPolynomial, map_add, gaussianPolynomialIntegral_leftPower,
    gaussianPolynomialIntegral_rightPower]
  norm_num [gaussianMomentPolynomial]

theorem circularNormPolynomial_sq_integral :
    gaussianPolynomialIntegral 2 (1 / 2) (circularNormPolynomial ^ 2) = 2 := by
  have he : circularNormPolynomial ^ 2 = (MvPolynomial.X 0) ^ 4 +
      (2 : ℂ) • ((MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2) + (MvPolynomial.X 1) ^ 4 := by
    simp only [circularNormPolynomial, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  rw [he, map_add, map_add, map_smul, gaussianPolynomialIntegral_leftPower,
    gaussianPolynomialIntegral_rightPower, gaussianPolynomialIntegral_two_powers]
  norm_num [gaussianMomentPolynomial, Polynomial.derivative_add, Polynomial.derivative_mul]

theorem circularGaussianPolynomial_sq_integral :
    gaussianPolynomialIntegral 2 (1 / 2) (circularGaussianPolynomial ^ 2) = 0 := by
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have he : circularGaussianPolynomial ^ 2 = (MvPolynomial.X 0) ^ 2 +
      (2 * Complex.I) • (MvPolynomial.X 0 * MvPolynomial.X 1) - (MvPolynomial.X 1) ^ 2 := by
    simp only [circularGaussianPolynomial, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
    linear_combination (MvPolynomial.X 1) ^ 2 * hI
  have hcross := gaussianPolynomialIntegral_two_powers (1 / 2) 1 1
  simp only [pow_one] at hcross
  rw [he, map_sub, map_add, map_smul, gaussianPolynomialIntegral_leftPower,
    gaussianPolynomialIntegral_rightPower, hcross]
  norm_num [gaussianMomentPolynomial]

end EllipticLaw
