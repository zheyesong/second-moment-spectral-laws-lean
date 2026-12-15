module

public import EllipticLaw.Appendix.RealGaussianForms
public import EllipticLaw.Appendix.GaussianCharacterization

/-! # Real Gaussian laws on proper real supports

The reciprocal pair is `(G, rho G + sqrt(1-rho^2) H)`, with independent real
standard Gaussians. Its real support has dimension two and both tau and kappa
equal rho. The diagonal is a real standard Gaussian on a one-dimensional support.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realGaussianDiagonalLabel : Coordinates 1 →ₗ[ℝ] ℂ :=
  coordinateFormLinearMap (fun _ => 1)

theorem realGaussianDiagonalLabel_apply (x : Coordinates 1) :
    realGaussianDiagonalLabel x=(x 0:ℂ) := by
  simp [realGaussianDiagonalLabel,coordinateFormLinearMap,coordinateLinearForm,Fin.sum_univ_one]

theorem realGaussianDiagonalLabel_faithful : Function.Injective realGaussianDiagonalLabel := by
  intro x y h
  have hh : x 0=y 0 := Complex.ofReal_injective (by simpa only [realGaussianDiagonalLabel_apply] using! h)
  ext i
  fin_cases i
  exact hh

theorem realGaussianDiagonalLabel_memLp_two :
    MemLp realGaussianDiagonalLabel 2 (gaussianCoordinateLaw 1 1) := by
  have hh := gaussian_coordinate_polynomial_memLp_two 1 (MvPolynomial.X (0:Fin 1))
  change MemLp (fun x => coordinatePolynomialEval (MvPolynomial.X (0:Fin 1)) x) 2
    (gaussianCoordinateLaw 1 1) at hh
  change MemLp (fun x => realGaussianDiagonalLabel x) 2 (gaussianCoordinateLaw 1 1)
  simpa only [coordinatePolynomialEval,realPolynomialEval,MvPolynomial.eval_X,
    realGaussianDiagonalLabel_apply] using! hh

theorem gaussianCoordinateLaw_one_complex_moment (k : ℕ) :
    (∫ x : Coordinates 1, (x 0:ℂ)^k ∂gaussianCoordinateLaw 1 1)=
      Complex.ofReal ((gaussianMomentPolynomial 1 k).eval 0) := by
  have hh := gaussian_coordinate_polynomial_integral 1
    (∏ i : Fin 1, (MvPolynomial.X i)^k)
  rw [gaussianPolynomialIntegral_prod_X_pow] at hh
  simpa only [Fin.prod_univ_one,coordinatePolynomialEval,realPolynomialEval,map_pow,
    MvPolynomial.eval_X] using! hh

theorem realGaussianDiagonalLabel_mean :
    (∫ x, realGaussianDiagonalLabel x ∂gaussianCoordinateLaw 1 1)=0 := by
  have hh := gaussianCoordinateLaw_one_complex_moment 1
  simpa [gaussianMomentPolynomial,realGaussianDiagonalLabel_apply] using! hh

theorem realGaussianDiagonalLabel_secondMoment :
    (∫ x, ‖realGaussianDiagonalLabel x‖^2 ∂gaussianCoordinateLaw 1 1)=1 := by
  have hh := gaussianCoordinateLaw_one_complex_moment 2
  simp only [← Complex.ofReal_pow,integral_complex_ofReal] at hh
  norm_num [gaussianMomentPolynomial] at hh
  simpa only [realGaussianDiagonalLabel_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using! hh

def realGaussianDiagonalLaw : DiagonalLaw where
  dim := 1
  dim_pos := by decide
  dim_le_two := by decide
  law := gaussianCoordinateLaw 1 1
  probability := inferInstance
  label := realGaussianDiagonalLabel
  faithful := realGaussianDiagonalLabel_faithful
  bounded_density := gaussianCoordinateLaw_bounded_density 1 1 (by norm_num)
  integrable_label := realGaussianDiagonalLabel_memLp_two.integrable (by norm_num)
  centered := realGaussianDiagonalLabel_mean
  square_integrable := memLp_norm_square_integrable realGaussianDiagonalLabel_memLp_two
  variance := realGaussianDiagonalLabel_secondMoment

theorem realGaussian_pair_faithful {ρ : ℝ} (hρ : |ρ| < 1) :
    Function.Injective (fun x : Coordinates 2 =>
      (realGaussianForm 1 0 x,realGaussianForm ρ (Real.sqrt (1-ρ^2)) x)) := by
  intro x y h
  have h0 := congrArg Complex.re (congrArg Prod.fst h)
  have h1 := congrArg Complex.re (congrArg Prod.snd h)
  simp only [realGaussianForm_apply,one_mul,zero_mul,add_zero,Complex.ofReal_re] at h0 h1
  have hp : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hs : Real.sqrt (1-ρ^2)≠0 := (Real.sqrt_pos.mpr hp).ne'
  rw [h0] at h1
  have h2 : x 1=y 1 := mul_left_cancel₀ hs (add_left_cancel h1)
  ext i
  fin_cases i
  · exact h0
  · exact h2

def realGaussianPairLaw (ρ : ℝ) (hρ : |ρ| < 1) : PairLaw where
  dim := 2
  dim_pos := by decide
  dim_le_four := by decide
  law := gaussianCoordinateLaw 2 1
  probability := inferInstance
  U := realGaussianForm 1 0
  V := realGaussianForm ρ (Real.sqrt (1-ρ^2))
  faithful := realGaussian_pair_faithful hρ
  bounded_density := gaussianCoordinateLaw_bounded_density 2 1 (by norm_num)
  integrable_U := (realGaussianForm_memLp_two 1 0).integrable (by norm_num)
  integrable_V := (realGaussianForm_memLp_two ρ (Real.sqrt (1-ρ^2))).integrable (by norm_num)
  centered_U := realGaussianForm_mean 1 0
  centered_V := realGaussianForm_mean ρ (Real.sqrt (1-ρ^2))
  square_integrable_U := memLp_norm_square_integrable (realGaussianForm_memLp_two 1 0)
  square_integrable_V := memLp_norm_square_integrable (realGaussianForm_memLp_two ρ (Real.sqrt (1-ρ^2)))
  variance_U := by simpa using realGaussianForm_secondMoment 1 0
  variance_V := by
    rw [realGaussianForm_secondMoment,Real.sq_sqrt
      (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ).le)]
    ring
  mixed_integrable := memLp_norm_square_integrable
    (realGaussianForm_product_memLp_two 1 0 ρ (Real.sqrt (1-ρ^2)))
  tau_lt_one := by
    rw [realGaussianForm_product_mean]
    simpa only [one_mul,zero_mul,add_zero,Complex.norm_real,Real.norm_eq_abs] using hρ
  kappa_lt_one := by
    simp_rw [realGaussianForm_conj]
    rw [realGaussianForm_product_mean]
    simpa only [one_mul,zero_mul,add_zero,Complex.norm_real,Real.norm_eq_abs] using hρ

theorem realGaussianPairLaw_tau (ρ : ℝ) (hρ : |ρ| < 1) :
    (realGaussianPairLaw ρ hρ).tau=(ρ:ℂ) := by
  change (∫ x, realGaussianForm 1 0 x*realGaussianForm ρ (Real.sqrt (1-ρ^2)) x
    ∂gaussianCoordinateLaw 2 1)=(ρ:ℂ)
  rw [realGaussianForm_product_mean]
  norm_num

theorem realGaussianPairLaw_kappa (ρ : ℝ) (hρ : |ρ| < 1) :
    (realGaussianPairLaw ρ hρ).kappa=(ρ:ℂ) := by
  change (∫ x, realGaussianForm 1 0 x*conj (realGaussianForm ρ (Real.sqrt (1-ρ^2)) x)
    ∂gaussianCoordinateLaw 2 1)=(ρ:ℂ)
  simp_rw [realGaussianForm_conj]
  rw [realGaussianForm_product_mean]
  norm_num

instance realGaussianPairLaw_isGaussian (ρ : ℝ) (hρ : |ρ| < 1) :
    ProbabilityTheory.IsGaussian (realGaussianPairLaw ρ hρ).law :=
  inferInstanceAs (ProbabilityTheory.IsGaussian (gaussianCoordinateLaw 2 1))

instance realGaussianDiagonalLaw_isGaussian : ProbabilityTheory.IsGaussian realGaussianDiagonalLaw.law :=
  inferInstanceAs (ProbabilityTheory.IsGaussian (gaussianCoordinateLaw 1 1))

end EllipticLaw
