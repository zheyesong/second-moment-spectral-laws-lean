module

public import EllipticLaw.Appendix.GaussianDensity

/-! # Exact finite-product Gaussian integration of complex polynomials -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realPolynomialEval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p

theorem gaussianReal_complex_power_integrable (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n) (gaussianReal 0 v) := by
  have hh := integrable_pow_of_mem_interior_integrableExpSet (X := id) (μ := gaussianReal 0 v)
    (by simp only [integrableExpSet_id_gaussianReal, interior_univ, Set.mem_univ]) n
  have he : (fun x : ℝ => (x : ℂ) ^ n) = (fun x => ((x ^ n : ℝ) : ℂ)) := by
    funext x
    exact (Complex.ofReal_pow x n).symm
  rw [he]
  simpa only [id_eq] using! hh.ofReal (𝕜 := ℂ)

theorem gaussianReal_complex_moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, (x : ℂ) ^ n ∂gaussianReal 0 v) =
      Complex.ofReal ((gaussianMomentPolynomial (v : ℝ) n).eval 0) := by
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal, gaussianReal_centered_moment]

theorem gaussian_product_monomial_integrable {n : ℕ} (v : ℝ≥0) (k : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i, (x i : ℂ) ^ k i)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 v)) :=
  Integrable.fintype_prod_dep (fun i => gaussianReal_complex_power_integrable v (k i))

theorem gaussian_product_polynomial_integrable {n : ℕ} (v : ℝ≥0) (p : MvPolynomial (Fin n) ℂ) :
    Integrable (realPolynomialEval p) (Measure.pi (fun _ : Fin n => gaussianReal 0 v)) := by
  have he : realPolynomialEval p = (fun x => ∑ k ∈ p.support, p.coeff k * ∏ i, (x i : ℂ) ^ k i) := by
    funext x
    exact MvPolynomial.eval_eq' _ p
  rw [he]
  exact integrable_finsetSum _ (fun k _ => (gaussian_product_monomial_integrable v k).const_mul _)

def gaussianPolynomialIntegral (n : ℕ) (v : ℝ≥0) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun p := ∫ x, realPolynomialEval p x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)
  map_add' p q := by
    change (∫ x, MvPolynomial.eval (fun i => (x i : ℂ)) (p + q) ∂Measure.pi (fun _ => gaussianReal 0 v)) = _
    simp_rw [map_add]
    exact integral_add (gaussian_product_polynomial_integrable v p) (gaussian_product_polynomial_integrable v q)
  map_smul' a p := by
    change (∫ x, MvPolynomial.eval (fun i => (x i : ℂ)) (a • p) ∂Measure.pi (fun _ => gaussianReal 0 v)) = _
    simp only [MvPolynomial.smul_eval]
    exact integral_const_mul a (realPolynomialEval p)

theorem gaussianPolynomialIntegral_prod_X_pow (n : ℕ) (v : ℝ≥0) (k : Fin n → ℕ) :
    gaussianPolynomialIntegral n v (∏ i, (MvPolynomial.X i) ^ k i) =
      ∏ i, Complex.ofReal ((gaussianMomentPolynomial (v : ℝ) (k i)).eval 0) := by
  change (∫ x, MvPolynomial.eval (fun i => (x i : ℂ)) (∏ i, (MvPolynomial.X i) ^ k i)
    ∂Measure.pi (fun _ => gaussianReal 0 v)) = _
  simp_rw [map_prod, map_pow, MvPolynomial.eval_X]
  have he := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => gaussianReal 0 v)
    (fun i (x : ℝ) => (x : ℂ) ^ k i)
  rw [show (∫ x : Fin n → ℝ, ∏ i, (x i : ℂ) ^ k i ∂Measure.pi (fun _ => gaussianReal 0 v)) =
    ∏ i, ∫ x : ℝ, (x : ℂ) ^ k i ∂gaussianReal 0 v from he]
  simp only [gaussianReal_complex_moment]

theorem gaussianPolynomialIntegral_two_powers (v : ℝ≥0) (p q : ℕ) :
    gaussianPolynomialIntegral 2 v ((MvPolynomial.X 0) ^ p * (MvPolynomial.X 1) ^ q) =
      Complex.ofReal ((gaussianMomentPolynomial (v : ℝ) p).eval 0) *
        Complex.ofReal ((gaussianMomentPolynomial (v : ℝ) q).eval 0) := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    gaussianPolynomialIntegral_prod_X_pow 2 v ![p, q]

theorem gaussianPolynomialIntegral_leftPower (v : ℝ≥0) (p : ℕ) :
    gaussianPolynomialIntegral 2 v ((MvPolynomial.X 0) ^ p) =
      Complex.ofReal ((gaussianMomentPolynomial (v : ℝ) p).eval 0) := by
  simpa only [pow_zero, mul_one, gaussianMomentPolynomial, Polynomial.eval_one, Complex.ofReal_one] using
    gaussianPolynomialIntegral_two_powers v p 0

theorem gaussianPolynomialIntegral_rightPower (v : ℝ≥0) (q : ℕ) :
    gaussianPolynomialIntegral 2 v ((MvPolynomial.X 1) ^ q) =
      Complex.ofReal ((gaussianMomentPolynomial (v : ℝ) q).eval 0) := by
  simpa only [pow_zero, one_mul, gaussianMomentPolynomial, Polynomial.eval_one, Complex.ofReal_one] using
    gaussianPolynomialIntegral_two_powers v 0 q

end EllipticLaw
