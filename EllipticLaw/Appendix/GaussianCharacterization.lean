module

public import EllipticLaw.Appendix.GaussianReferenceLaw

/-! # Gaussianity of the constructed reference measures -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussianCoordinateLaw_charFun (n : ℕ) (v : ℝ≥0) (t : Coordinates n) :
    charFun (gaussianCoordinateLaw n v) t =
      Complex.exp (-((v : ℝ) : ℂ) * ((‖t‖ ^ 2 : ℝ) : ℂ) / 2) := by
  unfold gaussianCoordinateLaw
  rw [charFun_pi]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  simp_rw [← Complex.ofReal_pow]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

theorem gaussianCoordinateLaw_eq_smul_stdGaussian (n : ℕ) (v : ℝ≥0) :
    gaussianCoordinateLaw n v = Measure.map (fun x : Coordinates n => Real.sqrt (v : ℝ) • x)
      (stdGaussian (Coordinates n)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [gaussianCoordinateLaw_charFun, charFun_map_smul, charFun_stdGaussian]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (v : ℝ)), mul_pow,
    Complex.ofReal_mul]
  have hs : (Real.sqrt (v : ℝ) : ℂ) ^ 2 = ((v : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt v.coe_nonneg]
  congr 1
  rw [hs, Complex.ofReal_pow]
  ring

instance gaussianCoordinateLaw_isGaussian (n : ℕ) (v : ℝ≥0) : IsGaussian (gaussianCoordinateLaw n v) := by
  rw [gaussianCoordinateLaw_eq_smul_stdGaussian]
  change IsGaussian (Measure.map ((Real.sqrt (v : ℝ)) • ContinuousLinearMap.id ℝ (Coordinates n))
    (stdGaussian (Coordinates n)))
  infer_instance

instance circularGaussianLaw_isGaussian : IsGaussian circularGaussianLaw :=
  inferInstanceAs (IsGaussian (gaussianCoordinateLaw 2 (1 / 2)))

instance gaussianPairCoordinateLaw_isGaussian : IsGaussian gaussianPairCoordinateLaw := by
  unfold gaussianPairCoordinateLaw
  infer_instance

end EllipticLaw
