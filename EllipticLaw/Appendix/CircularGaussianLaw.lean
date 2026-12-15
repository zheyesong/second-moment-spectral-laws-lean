module

public import EllipticLaw.Appendix.CircularGaussianPolynomials

/-! # An actual normalized circular Gaussian diagonal law -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def circularGaussianLaw : Measure (Coordinates 2) := gaussianCoordinateLaw 2 (1 / 2)

instance circularGaussianLaw_probability : IsProbabilityMeasure circularGaussianLaw :=
  inferInstanceAs (IsProbabilityMeasure (gaussianCoordinateLaw 2 (1 / 2)))

theorem circularGaussianLabel_memLp_two : MemLp circularGaussianLabel 2 circularGaussianLaw := by
  have he : coordinatePolynomialEval circularGaussianPolynomial = (fun x => circularGaussianLabel x) :=
    funext circularGaussianPolynomial_eval
  change MemLp (fun x => circularGaussianLabel x) 2 circularGaussianLaw
  rw [← he]
  exact gaussian_coordinate_polynomial_memLp_two (1 / 2) circularGaussianPolynomial

theorem circularGaussianLabel_mean : (∫ x, circularGaussianLabel x ∂circularGaussianLaw) = 0 := by
  have he : coordinatePolynomialEval circularGaussianPolynomial = (fun x => circularGaussianLabel x) :=
    funext circularGaussianPolynomial_eval
  rw [← he]
  exact (gaussian_coordinate_polynomial_integral (1 / 2) circularGaussianPolynomial).trans
    circularGaussianPolynomial_integral

theorem circularGaussianLabel_secondMoment :
    (∫ x, ‖circularGaussianLabel x‖ ^ 2 ∂circularGaussianLaw) = 1 := by
  have hh := (gaussian_coordinate_polynomial_integral (1 / 2) circularNormPolynomial).trans
    circularNormPolynomial_integral
  simp_rw [circularNormPolynomial_eval] at hh
  rw [integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh

theorem circularGaussianLabel_square_mean :
    (∫ x, circularGaussianLabel x ^ 2 ∂circularGaussianLaw) = 0 := by
  have he : coordinatePolynomialEval (circularGaussianPolynomial ^ 2) =
      (fun x => circularGaussianLabel x ^ 2) := by
    funext x
    change (MvPolynomial.eval (fun i => (x i : ℂ)) (circularGaussianPolynomial ^ 2)) = _
    rw [map_pow]
    exact congrArg (· ^ 2) (circularGaussianPolynomial_eval x)
  rw [← he]
  exact (gaussian_coordinate_polynomial_integral (1 / 2) (circularGaussianPolynomial ^ 2)).trans
    circularGaussianPolynomial_sq_integral

theorem circularNormPolynomial_sq_eval (x : Coordinates 2) :
    coordinatePolynomialEval (circularNormPolynomial ^ 2) x = ((‖circularGaussianLabel x‖ ^ 4 : ℝ) : ℂ) := by
  change (MvPolynomial.eval (fun i => (x i : ℂ)) (circularNormPolynomial ^ 2)) = _
  rw [map_pow]
  change coordinatePolynomialEval circularNormPolynomial x ^ 2 = _
  rw [circularNormPolynomial_eval, ← Complex.ofReal_pow]
  congr 1
  ring

theorem circularGaussianLabel_fourthMoment_integrable :
    Integrable (fun x => ‖circularGaussianLabel x‖ ^ 4) circularGaussianLaw := by
  have hi := (gaussian_coordinate_polynomial_integrable (1 / 2) (circularNormPolynomial ^ 2)).re
  have he : (fun x => (coordinatePolynomialEval (circularNormPolynomial ^ 2) x).re) =
      (fun x => ‖circularGaussianLabel x‖ ^ 4) := by
    funext x
    rw [circularNormPolynomial_sq_eval, Complex.ofReal_re]
  rw [← he]
  exact hi

theorem circularGaussianLabel_fourthMoment :
    (∫ x, ‖circularGaussianLabel x‖ ^ 4 ∂circularGaussianLaw) = 2 := by
  have hh := (gaussian_coordinate_polynomial_integral (1 / 2) (circularNormPolynomial ^ 2)).trans
    circularNormPolynomial_sq_integral
  simp_rw [circularNormPolynomial_sq_eval] at hh
  rw [integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh

def gaussianDiagonalLaw : DiagonalLaw where
  dim := 2
  dim_pos := by decide
  dim_le_two := le_refl _
  law := circularGaussianLaw
  probability := inferInstance
  label := circularGaussianLabel
  faithful := circularGaussianLabel_faithful
  bounded_density := gaussianCoordinateLaw_bounded_density 2 (1 / 2) (by norm_num)
  integrable_label := circularGaussianLabel_memLp_two.integrable (by norm_num)
  centered := circularGaussianLabel_mean
  square_integrable := memLp_norm_square_integrable circularGaussianLabel_memLp_two
  variance := circularGaussianLabel_secondMoment

end EllipticLaw
