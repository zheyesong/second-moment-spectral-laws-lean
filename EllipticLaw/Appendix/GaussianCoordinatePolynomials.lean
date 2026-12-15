module

public import EllipticLaw.Appendix.GaussianPolynomialIntegral
public import EllipticLaw.Appendix.MixtureError

/-! # Gaussian polynomial integrability in faithful Euclidean coordinates -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate NNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def coordinatePolynomialEval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Coordinates n) : ℂ :=
  realPolynomialEval p (fun i => x i)

theorem coordinatePolynomialEval_measurable {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Measurable (coordinatePolynomialEval p) := by
  unfold coordinatePolynomialEval realPolynomialEval
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem gaussian_coordinate_polynomial_integrable {n : ℕ} (v : ℝ≥0)
    (p : MvPolynomial (Fin n) ℂ) : Integrable (coordinatePolynomialEval p) (gaussianCoordinateLaw n v) := by
  unfold gaussianCoordinateLaw
  apply (integrable_map_measure (coordinatePolynomialEval_measurable p).aestronglyMeasurable
    (PiLp.volume_preserving_toLp (Fin n)).measurable.aemeasurable).mpr
  exact gaussian_product_polynomial_integrable v p

theorem gaussian_coordinate_polynomial_integral {n : ℕ} (v : ℝ≥0) (p : MvPolynomial (Fin n) ℂ) :
    (∫ x, coordinatePolynomialEval p x ∂gaussianCoordinateLaw n v) = gaussianPolynomialIntegral n v p := by
  unfold gaussianCoordinateLaw
  rw [integral_map (PiLp.volume_preserving_toLp (Fin n)).measurable.aemeasurable
    (coordinatePolynomialEval_measurable p).aestronglyMeasurable]
  rfl

theorem realPolynomialEval_conj {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) :
    realPolynomialEval (MvPolynomial.map (starRingEnd ℂ) p) x = conj (realPolynomialEval p x) := by
  have hh := MvPolynomial.map_eval (starRingEnd ℂ) (fun i => (x i : ℂ)) p
  simpa only [realPolynomialEval, Function.comp_def, Complex.conj_ofReal] using hh.symm

theorem coordinatePolynomialEval_normSquare {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Coordinates n) :
    (coordinatePolynomialEval (p * MvPolynomial.map (starRingEnd ℂ) p) x).re =
      ‖coordinatePolynomialEval p x‖ ^ 2 := by
  unfold coordinatePolynomialEval
  change (MvPolynomial.eval (fun i => (x i : ℂ)) (p * MvPolynomial.map (starRingEnd ℂ) p)).re = _
  rw [map_mul]
  change (realPolynomialEval p (fun i => x i) *
    realPolynomialEval (MvPolynomial.map (starRingEnd ℂ) p) (fun i => x i)).re = _
  rw [realPolynomialEval_conj]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem gaussian_coordinate_polynomial_memLp_two {n : ℕ} (v : ℝ≥0)
    (p : MvPolynomial (Fin n) ℂ) : MemLp (coordinatePolynomialEval p) 2 (gaussianCoordinateLaw n v) := by
  have hi := gaussian_coordinate_polynomial_integrable v p
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  have hn := (gaussian_coordinate_polynomial_integrable v (p * MvPolynomial.map (starRingEnd ℂ) p)).re
  have he : (fun x => ‖coordinatePolynomialEval p x‖ ^ 2) =
      (fun x => (coordinatePolynomialEval (p * MvPolynomial.map (starRingEnd ℂ) p) x).re) :=
    funext (fun x => (coordinatePolynomialEval_normSquare p x).symm)
  rw [he]
  exact hn

end EllipticLaw
