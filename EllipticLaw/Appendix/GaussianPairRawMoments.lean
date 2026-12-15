module

public import EllipticLaw.Appendix.GaussianPairRaw

/-! # Exact reciprocal Gaussian second and mixed fourth moments -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussianRaw_factor_centered (f : Coordinates 2 → ℂ) :
    (∫ p, f p.1 * circularGaussianLabel p.2 ∂gaussianRawMeasure) = 0 := by
  rw [integral_prod_mul, circularGaussianLabel_mean, mul_zero]

theorem gaussianRaw_factor_conj_centered (f : Coordinates 2 → ℂ) :
    (∫ p, f p.1 * conj (circularGaussianLabel p.2) ∂gaussianRawMeasure) = 0 := by
  have hh := integral_prod_mul (μ := circularGaussianLaw) (ν := circularGaussianLaw) f
    (fun x => conj (circularGaussianLabel x))
  rw [show (∫ p, f p.1 * conj (circularGaussianLabel p.2) ∂gaussianRawMeasure) =
    (∫ x, f x ∂circularGaussianLaw) * (∫ x, conj (circularGaussianLabel x) ∂circularGaussianLaw) from hh]
  rw [integral_conj, circularGaussianLabel_mean]
  simp

theorem complex_secondMoment_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℂ) (c : ℂ) :
    (∫ x, ‖c * f x‖ ^ 2 ∂μ) = ‖c‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simp only [norm_mul, mul_pow, integral_const_mul]

theorem gaussianRawUV_mean (tau : ℂ) :
    (∫ p, gaussianRawU p * gaussianRawV tau p ∂gaussianRawMeasure) = tau := by
  have h1 := ((circularGaussian_normSquare_memLp.comp_fst circularGaussianLaw).const_mul tau).integrable (by norm_num)
  have h2 := ((memLp_two_independent_mul circularGaussianLabel_memLp_two circularGaussianLabel_memLp_two).const_mul
    (gaussianResidualScale tau : ℂ)).integrable (by norm_num)
  have hN : (∫ p : Coordinates 2 × Coordinates 2, ((‖circularGaussianLabel p.1‖ ^ 2 : ℝ) : ℂ)
      ∂gaussianRawMeasure) = 1 := by
    rw [integral_complex_ofReal]
    change Complex.ofReal (∫ p, ‖gaussianRawU p‖ ^ 2 ∂gaussianRawMeasure) = 1
    rw [gaussianRawU_secondMoment]
    norm_num
  rw [gaussianRawUV_decomposition, integral_add h1 h2, integral_const_mul, integral_const_mul,
    hN, gaussianRaw_factor_centered circularGaussianLabel]
  simp

theorem gaussianRawU_conjV_mean (tau : ℂ) :
    (∫ p, gaussianRawU p * conj (gaussianRawV tau p) ∂gaussianRawMeasure) = 0 := by
  have h1 : Integrable (fun p => conj tau * (gaussianRawU p * gaussianRawU p)) gaussianRawMeasure :=
    (gaussianRawU_memLp.integrable_mul gaussianRawU_memLp).const_mul (conj tau)
  have h2 := (complex_gram_integrable gaussianRawU_memLp gaussianRawZ_memLp).const_mul
    (gaussianResidualScale tau : ℂ)
  have he : (fun p => gaussianRawU p * conj (gaussianRawV tau p)) =
      (fun p => conj tau * (gaussianRawU p * gaussianRawU p) +
        (gaussianResidualScale tau : ℂ) * (gaussianRawU p * conj (gaussianRawZ p))) := by
    funext p
    simp only [gaussianRawV, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [he, integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hs : (∫ p, gaussianRawU p * gaussianRawU p ∂gaussianRawMeasure) = 0 := by
    have hi : Integrable (fun x => circularGaussianLabel x ^ 2) circularGaussianLaw := by
      simpa only [pow_two] using! circularGaussianLabel_memLp_two.integrable_mul circularGaussianLabel_memLp_two
    have hh := (integral_comp_measurePreserving
      (show MeasurePreserving Prod.fst gaussianRawMeasure circularGaussianLaw from measurePreserving_fst)
      hi.aestronglyMeasurable).trans circularGaussianLabel_square_mean
    simpa only [pow_two, gaussianRawU] using hh
  rw [hs]
  change _ + (gaussianResidualScale tau : ℂ) *
    (∫ p, circularGaussianLabel p.1 * conj (circularGaussianLabel p.2) ∂gaussianRawMeasure) = 0
  rw [gaussianRaw_factor_conj_centered circularGaussianLabel]
  simp

theorem gaussianRawV_cross_mean (tau : ℂ) :
    (∫ p, (tau * conj (gaussianRawU p)) * conj ((gaussianResidualScale tau : ℂ) * gaussianRawZ p)
      ∂gaussianRawMeasure) = 0 := by
  have he : (fun p => (tau * conj (gaussianRawU p)) * conj ((gaussianResidualScale tau : ℂ) * gaussianRawZ p)) =
      (fun p => (tau * (gaussianResidualScale tau : ℂ)) *
        (conj (circularGaussianLabel p.1) * conj (circularGaussianLabel p.2))) := by
    funext p
    simp only [gaussianRawU, gaussianRawZ, map_mul, Complex.conj_ofReal]
    ring
  rw [he, integral_const_mul, gaussianRaw_factor_conj_centered (fun x => conj (circularGaussianLabel x)), mul_zero]

theorem gaussianRawV_secondMoment {tau : ℂ} (ht : ‖tau‖ < 1) :
    (∫ p, ‖gaussianRawV tau p‖ ^ 2 ∂gaussianRawMeasure) = 1 := by
  have h1 := (complex_memLp_conj gaussianRawU_memLp).const_mul tau
  have h2 := gaussianRawZ_memLp.const_mul (gaussianResidualScale tau : ℂ)
  have hh := complex_secondMoment_add gaussianRawMeasure h1 h2
  change (∫ p, ‖gaussianRawV tau p‖ ^ 2 ∂gaussianRawMeasure) = _ at hh
  simp only [complex_secondMoment_const_mul, Complex.norm_conj, gaussianRawU_secondMoment,
    gaussianRawZ_secondMoment, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    gaussianRawV_cross_mean, Complex.zero_re, mul_zero, add_zero, mul_one] at hh
  rw [hh, gaussianResidualScale_sq ht]
  ring

theorem gaussianRawUV_cross_mean (tau : ℂ) :
    (∫ p, (tau * ((‖circularGaussianLabel p.1‖ ^ 2 : ℝ) : ℂ)) *
      conj ((gaussianResidualScale tau : ℂ) * (circularGaussianLabel p.1 * circularGaussianLabel p.2))
      ∂gaussianRawMeasure) = 0 := by
  have he : (fun p : Coordinates 2 × Coordinates 2 =>
      (tau * ((‖circularGaussianLabel p.1‖ ^ 2 : ℝ) : ℂ)) *
        conj ((gaussianResidualScale tau : ℂ) * (circularGaussianLabel p.1 * circularGaussianLabel p.2))) =
      (fun p => (tau * (gaussianResidualScale tau : ℂ)) *
        ((((‖circularGaussianLabel p.1‖ ^ 2 : ℝ) : ℂ) * conj (circularGaussianLabel p.1)) *
          conj (circularGaussianLabel p.2))) := by
    funext p
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [he, integral_const_mul, gaussianRaw_factor_conj_centered
    (fun x => ((‖circularGaussianLabel x‖ ^ 2 : ℝ) : ℂ) * conj (circularGaussianLabel x)), mul_zero]

theorem gaussianRawUV_secondMoment {tau : ℂ} (ht : ‖tau‖ < 1) :
    (∫ p, ‖gaussianRawU p * gaussianRawV tau p‖ ^ 2 ∂gaussianRawMeasure) = 1 + ‖tau‖ ^ 2 := by
  have h1 := (circularGaussian_normSquare_memLp.comp_fst circularGaussianLaw).const_mul tau
  have h2 := (memLp_two_independent_mul circularGaussianLabel_memLp_two circularGaussianLabel_memLp_two).const_mul
    (gaussianResidualScale tau : ℂ)
  have hh := complex_secondMoment_add gaussianRawMeasure h1 h2
  have hN : (∫ p : Coordinates 2 × Coordinates 2,
      ‖circularGaussianLabel p.1‖ ^ 4 ∂gaussianRawMeasure) = 2 := by
    exact (integral_comp_measurePreserving
      (show MeasurePreserving Prod.fst gaussianRawMeasure circularGaussianLaw from measurePreserving_fst)
      circularGaussianLabel_fourthMoment_integrable.aestronglyMeasurable).trans circularGaussianLabel_fourthMoment
  have hUZ : (∫ p : Coordinates 2 × Coordinates 2,
      ‖circularGaussianLabel p.1 * circularGaussianLabel p.2‖ ^ 2 ∂gaussianRawMeasure) = 1 := by
    simp only [norm_mul, mul_pow]
    have hh := integral_prod_mul (μ := circularGaussianLaw) (ν := circularGaussianLaw)
      (fun x => ‖circularGaussianLabel x‖ ^ 2) (fun x => ‖circularGaussianLabel x‖ ^ 2)
    rw [circularGaussianLabel_secondMoment] at hh
    simpa only [one_mul] using hh
  have he := gaussianRawUV_decomposition tau
  change (∫ p, ‖(fun p => gaussianRawU p * gaussianRawV tau p) p‖ ^ 2 ∂gaussianRawMeasure) = _
  rw [he]
  rw [hh]
  simp only [complex_secondMoment_const_mul, hUZ, gaussianRawUV_cross_mean,
    Complex.zero_re, mul_zero, add_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [gaussianResidualScale_sq ht]
  ring_nf
  rw [hN]
  ring

end EllipticLaw
