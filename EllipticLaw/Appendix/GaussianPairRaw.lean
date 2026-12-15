module

public import EllipticLaw.Appendix.GaussianPairCoordinates
public import EllipticLaw.Appendix.ComplexSecondMoments
public import EllipticLaw.Appendix.BilinearPairFunctions
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # The reference pair on two independent circular Gaussian blocks -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev gaussianRawMeasure := circularGaussianLaw.prod circularGaussianLaw

def gaussianRawU (p : Coordinates 2 × Coordinates 2) : ℂ := circularGaussianLabel p.1
def gaussianRawZ (p : Coordinates 2 × Coordinates 2) : ℂ := circularGaussianLabel p.2
def gaussianRawV (tau : ℂ) (p : Coordinates 2 × Coordinates 2) : ℂ :=
  tau * conj (gaussianRawU p) + (gaussianResidualScale tau : ℂ) * gaussianRawZ p

theorem gaussianRawU_memLp : MemLp gaussianRawU 2 gaussianRawMeasure :=
  circularGaussianLabel_memLp_two.comp_fst circularGaussianLaw

theorem gaussianRawZ_memLp : MemLp gaussianRawZ 2 gaussianRawMeasure :=
  circularGaussianLabel_memLp_two.comp_snd circularGaussianLaw

theorem gaussianRawV_memLp (tau : ℂ) : MemLp (gaussianRawV tau) 2 gaussianRawMeasure :=
  ((complex_memLp_conj gaussianRawU_memLp).const_mul tau).add
    (gaussianRawZ_memLp.const_mul (gaussianResidualScale tau : ℂ))

theorem circularGaussian_normSquare_memLp :
    MemLp (fun x => ((‖circularGaussianLabel x‖ ^ 2 : ℝ) : ℂ)) 2 circularGaussianLaw := by
  have he : coordinatePolynomialEval circularNormPolynomial =
      (fun x => ((‖circularGaussianLabel x‖ ^ 2 : ℝ) : ℂ)) := funext circularNormPolynomial_eval
  rw [← he]
  exact gaussian_coordinate_polynomial_memLp_two (1 / 2) circularNormPolynomial

theorem gaussianRawUV_decomposition (tau : ℂ) :
    (fun p => gaussianRawU p * gaussianRawV tau p) =
      (fun p => tau * ((‖circularGaussianLabel p.1‖ ^ 2 : ℝ) : ℂ) +
        (gaussianResidualScale tau : ℂ) * (circularGaussianLabel p.1 * circularGaussianLabel p.2)) := by
  funext p
  dsimp only [gaussianRawU, gaussianRawV, gaussianRawZ]
  rw [← mul_conj_real_norm_square]
  ring

theorem gaussianRawUV_memLp (tau : ℂ) :
    MemLp (fun p => gaussianRawU p * gaussianRawV tau p) 2 gaussianRawMeasure := by
  rw [gaussianRawUV_decomposition]
  exact ((circularGaussian_normSquare_memLp.comp_fst circularGaussianLaw).const_mul tau).add
    ((memLp_two_independent_mul circularGaussianLabel_memLp_two circularGaussianLabel_memLp_two).const_mul _)

theorem gaussianRawU_mean : (∫ p, gaussianRawU p ∂gaussianRawMeasure) = 0 := by
  simpa only [gaussianRawU, gaussianRawMeasure, integral_fun_fst, probReal_univ, one_smul] using circularGaussianLabel_mean

theorem gaussianRawZ_mean : (∫ p, gaussianRawZ p ∂gaussianRawMeasure) = 0 := by
  simpa only [gaussianRawZ, gaussianRawMeasure, integral_fun_snd, probReal_univ, one_smul] using circularGaussianLabel_mean

theorem gaussianRawV_mean (tau : ℂ) : (∫ p, gaussianRawV tau p ∂gaussianRawMeasure) = 0 := by
  have h1 := ((complex_memLp_conj gaussianRawU_memLp).const_mul tau).integrable (by norm_num)
  have h2 := (gaussianRawZ_memLp.const_mul (gaussianResidualScale tau : ℂ)).integrable (by norm_num)
  change (∫ p, tau * conj (gaussianRawU p) + (gaussianResidualScale tau : ℂ) * gaussianRawZ p ∂gaussianRawMeasure) = 0
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_conj,
    gaussianRawU_mean, gaussianRawZ_mean]
  simp

theorem gaussianRawU_secondMoment : (∫ p, ‖gaussianRawU p‖ ^ 2 ∂gaussianRawMeasure) = 1 := by
  exact (integral_comp_measurePreserving
    (show MeasurePreserving Prod.fst gaussianRawMeasure circularGaussianLaw from measurePreserving_fst)
    (memLp_norm_square_integrable circularGaussianLabel_memLp_two).aestronglyMeasurable).trans
      circularGaussianLabel_secondMoment

theorem gaussianRawZ_secondMoment : (∫ p, ‖gaussianRawZ p‖ ^ 2 ∂gaussianRawMeasure) = 1 := by
  exact (integral_comp_measurePreserving
    (show MeasurePreserving Prod.snd gaussianRawMeasure circularGaussianLaw from measurePreserving_snd)
    (memLp_norm_square_integrable circularGaussianLabel_memLp_two).aestronglyMeasurable).trans
      circularGaussianLabel_secondMoment

end EllipticLaw
