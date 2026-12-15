module

public import EllipticLaw.Appendix.GaussianQuadraticBounds
public import EllipticLaw.Appendix.EuclideanMatrixSampling

/-! # Gaussian concentration with a dimension independent covariance bound -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussianCovarianceRoot_opNorm_le {d : ℕ} (μ : Measure (Coordinates d)) [IsGaussian μ]
    {C : ℝ} (hC : 0 ≤ C) (hμ : HasCenteredQuadraticBound μ C) :
    ‖gaussianCovarianceRoot μ‖ ≤ Real.sqrt C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))).mp
  rw [gaussianCovarianceRoot_norm_square,mul_pow,Real.sq_sqrt hC]
  have h := hμ.2 (innerSL ℝ x)
  simpa only [innerSL_apply_norm] using! h

theorem centeredGaussian_mgf_bound {d : ℕ} (μ : Measure (Coordinates d)) [IsGaussian μ]
    {C : ℝ} (hC : 0 ≤ C) (hμ : HasCenteredQuadraticBound μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ x, ‖fderiv ℝ F x‖ ≤ L) (t : ℝ) :
    Integrable (fun x => Real.exp (t*F x)) μ ∧
      mgf F μ t ≤ Real.exp (t*(∫ x, F x ∂μ)+12*C*L^2*t^2) := by
  let T := gaussianCovarianceRoot μ
  have hMP : MeasurePreserving T (stdGaussian (Coordinates d)) μ :=
    ⟨T.continuous.measurable,(centeredGaussian_eq_map_root μ hμ.1).symm⟩
  have hFT : ContDiff ℝ 1 (fun x => F (T x)) := hF.comp T.contDiff
  have hD (x : Coordinates d) : ‖fderiv ℝ (fun y => F (T y)) x‖ ≤ L*Real.sqrt C := by
    have hder : HasFDerivAt (fun y => F (T y)) ((fderiv ℝ F (T x)).comp T) x :=
      (hF.differentiable (by norm_num) (T x)).hasFDerivAt.comp x T.hasFDerivAt
    rw [hder.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hgrad _) (gaussianCovarianceRoot_opNorm_le μ hC hμ) (norm_nonneg _) hL)
  have hh := stdGaussian_mgf_bound hFT (mul_nonneg hL (Real.sqrt_nonneg C)) hD t
  have hmi := hMP.integrable_comp (g := fun x => Real.exp (t*F x))
    ((continuous_const.mul hF.continuous).rexp.measurable.aestronglyMeasurable)
  refine ⟨hmi.mp hh.1,?_⟩
  have hmean := integral_comp_measurePreserving hMP (g := F) hF.continuous.measurable.aestronglyMeasurable
  have hexp := integral_comp_measurePreserving hMP (g := fun x => Real.exp (t*F x))
    ((continuous_const.mul hF.continuous).rexp.measurable.aestronglyMeasurable)
  have hb := hh.2
  change (∫ x, Real.exp (t*F (T x)) ∂stdGaussian (Coordinates d)) ≤ _ at hb
  rw [hexp,hmean,mul_pow,Real.sq_sqrt hC] at hb
  convert! hb using 1 <;> ring

theorem centeredGaussian_log_mgf_square_bound {d : ℕ} (μ : Measure (Coordinates d)) [IsGaussian μ]
    {C G : ℝ} (hC : 0 ≤ C) (hμ : HasCenteredQuadraticBound μ C) (hG : 0 ≤ G)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F)
    (hgrad : ∀ x, ‖fderiv ℝ F x‖^2 ≤ G) (t : ℝ) :
    Integrable (fun x => Real.exp (t*F x)) μ ∧
      Real.log (mgf F μ t) ≤ t*(∫ x, F x ∂μ)+12*C*G*t^2 := by
  have hD (x : Coordinates d) : ‖fderiv ℝ F x‖ ≤ Real.sqrt G :=
    (Real.le_sqrt (norm_nonneg _) hG).mpr (hgrad x)
  have hh := centeredGaussian_mgf_bound μ hC hμ hF (Real.sqrt_nonneg G) hD t
  refine ⟨hh.1,?_⟩
  have hb := Real.log_le_log (mgf_pos hh.1) hh.2
  rw [Real.log_exp,Real.sq_sqrt hG] at hb
  exact hb

def matrixGaussianCovarianceBound (P : PairLaw) (D : DiagonalLaw) : ℝ :=
  max (∫ x : Coordinates P.dim, ‖x‖^2 ∂P.law) (∫ x : Coordinates D.dim, ‖x‖^2 ∂D.law)

theorem matrixGaussianCovarianceBound_nonneg (P : PairLaw) (D : DiagonalLaw) :
    0 ≤ matrixGaussianCovarianceBound P D :=
  (integral_nonneg (fun _ => sq_nonneg _)).trans (le_max_left _ _)

instance matrixCoordinateLaw_isGaussian (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law] (n : ℕ) : IsGaussian (matrixCoordinateLaw P D n) := by
  unfold matrixCoordinateLaw
  haveI := euclideanBlockLaw_isGaussian P.law (n*n)
  haveI := euclideanBlockLaw_isGaussian D.law n
  exact euclideanProductLaw_isGaussian _ _

theorem matrixCoordinateLaw_gaussian_quadratic_bound (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law] (n : ℕ) :
    HasCenteredQuadraticBound (matrixCoordinateLaw P D n) (matrixGaussianCovarianceBound P D) := by
  have hP := HasCenteredQuadraticBound.of_norm_secondMoment P.law P.memLp_coordinates P.centered_coordinates
  have hD := HasCenteredQuadraticBound.of_norm_secondMoment D.law D.memLp_coordinates D.centered_coordinates
  exact (hP.independent_blocks P.law (integral_nonneg (fun _ => sq_nonneg _)) (n*n)).euclidean_product
    (euclideanBlockLaw P.law (n*n)) (euclideanBlockLaw D.law n)
    (hD.independent_blocks D.law (integral_nonneg (fun _ => sq_nonneg _)) n)

end EllipticLaw
