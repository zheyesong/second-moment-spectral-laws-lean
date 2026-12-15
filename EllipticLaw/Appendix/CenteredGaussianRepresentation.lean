module

public import EllipticLaw.Appendix.GaussianConcentrationFromCubes
public import EllipticLaw.Appendix.GaussianCharacterization
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # A centered Gaussian is the square-root covariance image of a standard Gaussian -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Matrix

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateCovariance_posSemidef {d : ℕ} (μ : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) : (coordinateCovariance μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,coordinateCovariance,mul_comm]
  · intro a
    rw [coordinateCovariance_quadratic μ
      (integrable_coordinateProduct_of_memLp μ hμ)]
    exact integral_nonneg (fun _ => sq_nonneg _)

theorem centeredGaussian_eq_multivariateGaussian {d : ℕ}
    (μ : Measure (Coordinates d)) [IsGaussian μ]
    (hc : (∫ x : Coordinates d, x ∂μ)=0) :
    μ = multivariateGaussian 0 (coordinateCovariance μ) := by
  have hμ : MemLp (fun x : Coordinates d => x) 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
  have hΓ := coordinateCovariance_posSemidef μ hμ
  apply IsGaussian.ext
  · simpa only [Function.id_def,integral_id_multivariateGaussian] using hc
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    intro i j
    rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply hμ,covarianceBilin_multivariateGaussian hΓ]
    simp only [Function.id_def,hc,sub_zero,OrthonormalBasis.coe_toBasis]
    simp [EuclideanSpace.basisFun_apply,PiLp.inner_apply,coordinateCovariance,Matrix.mulVec,dotProduct]

def gaussianCovarianceRoot {d : ℕ} (μ : Measure (Coordinates d)) : Coordinates d →L[ℝ] Coordinates d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt (coordinateCovariance μ))

theorem centeredGaussian_eq_map_root {d : ℕ}
    (μ : Measure (Coordinates d)) [IsGaussian μ]
    (hc : (∫ x : Coordinates d, x ∂μ)=0) :
    μ = Measure.map (gaussianCovarianceRoot μ) (stdGaussian (Coordinates d)) := by
  calc
    μ = multivariateGaussian 0 (coordinateCovariance μ) := centeredGaussian_eq_multivariateGaussian μ hc
    _ = _ := by simp only [multivariateGaussian,zero_add,gaussianCovarianceRoot]

theorem gaussianCovarianceRoot_norm_square {d : ℕ}
    (μ : Measure (Coordinates d)) [IsGaussian μ] (x : Coordinates d) :
    ‖gaussianCovarianceRoot μ x‖^2 = ∫ y, (inner ℝ x y)^2 ∂μ := by
  have hμ : MemLp (fun y : Coordinates d => y) 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
  have hΓ := coordinateCovariance_posSemidef μ hμ
  let T := gaussianCovarianceRoot μ
  have hT : IsSelfAdjoint T := (CFC.sqrt_nonneg (coordinateCovariance μ)).isSelfAdjoint.map _
  have hTT : T*T = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (coordinateCovariance μ) := by
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt (coordinateCovariance μ))) *
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt (coordinateCovariance μ))) = _
    rw [← map_mul,CFC.sqrt_mul_sqrt_self _ hΓ.nonneg]
  calc
    ‖T x‖^2 = inner ℝ (T x) (T x) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (T (T x)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left,hT.adjoint_eq]
      exact real_inner_comm _ _
    _ = inner ℝ x ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (coordinateCovariance μ)) x) := by
      rw [← ContinuousLinearMap.mul_apply,hTT]
    _ = _ := by
      rw [inner_toEuclideanCLM]
      exact coordinateCovariance_quadratic μ (integrable_coordinateProduct_of_memLp μ hμ) x.ofLp

end EllipticLaw
