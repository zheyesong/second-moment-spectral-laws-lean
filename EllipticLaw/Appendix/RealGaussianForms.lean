module

public import EllipticLaw.Appendix.GaussianCoordinatePolynomials
public import EllipticLaw.Appendix.CoordinateLinearForms

/-! # Exact moments of real two-coordinate Gaussian linear forms -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realGaussianForm (a b : ℝ) : Coordinates 2 →ₗ[ℝ] ℂ :=
  coordinateFormLinearMap ![(a:ℂ),(b:ℂ)]

def realGaussianFormPolynomial (a b : ℝ) : MvPolynomial (Fin 2) ℂ :=
  (a:ℂ) • MvPolynomial.X 0+(b:ℂ) • MvPolynomial.X 1

theorem realGaussianForm_apply (a b : ℝ) (x : Coordinates 2) :
    realGaussianForm a b x=((a*x 0+b*x 1:ℝ):ℂ) := by
  simp [realGaussianForm,coordinateFormLinearMap,coordinateLinearForm,Fin.sum_univ_two]

theorem realGaussianFormPolynomial_eval (a b : ℝ) (x : Coordinates 2) :
    coordinatePolynomialEval (realGaussianFormPolynomial a b) x=realGaussianForm a b x := by
  simp only [realGaussianFormPolynomial,coordinatePolynomialEval,realPolynomialEval,
    MvPolynomial.smul_eq_C_mul,map_add,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    realGaussianForm_apply,Complex.ofReal_add,Complex.ofReal_mul]

theorem realGaussianForm_memLp_two (a b : ℝ) :
    MemLp (realGaussianForm a b) 2 (gaussianCoordinateLaw 2 1) := by
  have hh := gaussian_coordinate_polynomial_memLp_two 1 (realGaussianFormPolynomial a b)
  change MemLp (fun x => coordinatePolynomialEval (realGaussianFormPolynomial a b) x) 2
    (gaussianCoordinateLaw 2 1) at hh
  simpa only [realGaussianFormPolynomial_eval] using! hh

theorem realGaussianForm_product_memLp_two (a b c d : ℝ) :
    MemLp (fun x => realGaussianForm a b x*realGaussianForm c d x) 2
      (gaussianCoordinateLaw 2 1) := by
  have hh := gaussian_coordinate_polynomial_memLp_two 1
    (realGaussianFormPolynomial a b*realGaussianFormPolynomial c d)
  have he (x : Coordinates 2) : coordinatePolynomialEval
      (realGaussianFormPolynomial a b*realGaussianFormPolynomial c d) x=
      realGaussianForm a b x*realGaussianForm c d x := by
    simp only [coordinatePolynomialEval,realPolynomialEval,map_mul]
    exact congrArg₂ (·*·) (realGaussianFormPolynomial_eval a b x) (realGaussianFormPolynomial_eval c d x)
  change MemLp (fun x => coordinatePolynomialEval
    (realGaussianFormPolynomial a b*realGaussianFormPolynomial c d) x) 2 (gaussianCoordinateLaw 2 1) at hh
  simpa only [he] using! hh

theorem realGaussianForm_mean (a b : ℝ) :
    (∫ x, realGaussianForm a b x ∂gaussianCoordinateLaw 2 1)=0 := by
  have hh := gaussian_coordinate_polynomial_integral 1 (realGaussianFormPolynomial a b)
  simp only [realGaussianFormPolynomial_eval] at hh
  rw [hh,realGaussianFormPolynomial,map_add,map_smul,map_smul]
  have h0 := gaussianPolynomialIntegral_leftPower 1 1
  have h1 := gaussianPolynomialIntegral_rightPower 1 1
  simp only [pow_one] at h0 h1
  rw [h0,h1]
  norm_num [gaussianMomentPolynomial]

theorem realGaussianForm_product_mean (a b c d : ℝ) :
    (∫ x, realGaussianForm a b x*realGaussianForm c d x ∂gaussianCoordinateLaw 2 1)=
      ((a*c+b*d:ℝ):ℂ) := by
  have he : realGaussianFormPolynomial a b*realGaussianFormPolynomial c d=
      (a*c:ℂ) • ((MvPolynomial.X 0)^2)+(a*d+b*c:ℂ) • (MvPolynomial.X 0*MvPolynomial.X 1)+
        (b*d:ℂ) • ((MvPolynomial.X 1)^2) := by
    simp only [realGaussianFormPolynomial,MvPolynomial.smul_eq_C_mul,map_mul,map_add]
    ring
  have hh := gaussian_coordinate_polynomial_integral 1
    (realGaussianFormPolynomial a b*realGaussianFormPolynomial c d)
  have hev (x : Coordinates 2) : coordinatePolynomialEval
      (realGaussianFormPolynomial a b*realGaussianFormPolynomial c d) x=
      realGaussianForm a b x*realGaussianForm c d x := by
    simp only [coordinatePolynomialEval,realPolynomialEval,map_mul]
    exact congrArg₂ (·*·) (realGaussianFormPolynomial_eval a b x) (realGaussianFormPolynomial_eval c d x)
  simp only [hev] at hh
  rw [hh,he,map_add,map_add,map_smul,map_smul,map_smul,
    gaussianPolynomialIntegral_leftPower,gaussianPolynomialIntegral_rightPower]
  have hcross := gaussianPolynomialIntegral_two_powers 1 1 1
  simp only [pow_one] at hcross
  rw [hcross]
  norm_num [gaussianMomentPolynomial]

theorem realGaussianForm_norm_square (a b : ℝ) (x : Coordinates 2) :
    ((‖realGaussianForm a b x‖^2:ℝ):ℂ)=realGaussianForm a b x*realGaussianForm a b x := by
  rw [realGaussianForm_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,pow_two]

theorem realGaussianForm_secondMoment (a b : ℝ) :
    (∫ x, ‖realGaussianForm a b x‖^2 ∂gaussianCoordinateLaw 2 1)=a^2+b^2 := by
  have hh := realGaussianForm_product_mean a b a b
  simp_rw [← realGaussianForm_norm_square] at hh
  rw [integral_complex_ofReal] at hh
  have ht := Complex.ofReal_injective hh
  simpa only [pow_two] using ht

theorem realGaussianForm_conj (a b : ℝ) (x : Coordinates 2) :
    conj (realGaussianForm a b x)=realGaussianForm a b x := by
  rw [realGaussianForm_apply,Complex.conj_ofReal]

end EllipticLaw
