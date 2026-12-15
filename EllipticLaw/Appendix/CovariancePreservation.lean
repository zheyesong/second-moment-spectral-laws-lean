module

public import EllipticLaw.Appendix.CovariancePositivity
public import EllipticLaw.Appendix.PairMoments

/-! # Appendix A.5: exact real-coordinate covariance preserves the complex pair moments -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def linearCoordinateCoefficients (L : Coordinates d →ₗ[ℝ] ℂ) (i : Fin d) : ℂ :=
  L ((EuclideanSpace.basisFun (Fin d) ℝ) i)

theorem linear_eq_coordinateLinearForm (L : Coordinates d →ₗ[ℝ] ℂ) (x : Coordinates d) :
    L x = coordinateLinearForm (linearCoordinateCoefficients L) (fun i => x i) := by
  calc
    L x = L (∑ i, (EuclideanSpace.basisFun (Fin d) ℝ).repr x i • (EuclideanSpace.basisFun (Fin d) ℝ) i) :=
      congrArg L ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
    _ = _ := by
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, Complex.real_smul,
        coordinateLinearForm, linearCoordinateCoefficients, mul_comm]

theorem integrable_coordinateProduct_of_memLp (μ : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (i j : Fin d) :
    Integrable (fun x : Coordinates d => x i * x j) μ :=
  (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_mul
    (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))

theorem complex_linear_pair_moment_of_covariance (μ ν : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (hν : MemLp (fun x : Coordinates d => x) 2 ν)
    (hcov : coordinateCovariance μ = coordinateCovariance ν) (L K : Coordinates d →ₗ[ℝ] ℂ) :
    (∫ x, L x * K x ∂μ) = ∫ x, L x * K x ∂ν := by
  have h := linear_pair_moment_of_covariance μ ν (fun x : Coordinates d => fun i => x i)
    (fun x : Coordinates d => fun i => x i)
    (fun i j => (integrable_coordinateProduct_of_memLp μ hμ i j).ofReal)
    (fun i j => (integrable_coordinateProduct_of_memLp ν hν i j).ofReal)
    (fun i j => by
      rw [integral_complex_ofReal, integral_complex_ofReal]
      exact congrArg Complex.ofReal (congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hcov))
    (linearCoordinateCoefficients L) (linearCoordinateCoefficients K)
  simpa only [← linear_eq_coordinateLinearForm] using h


theorem complex_linear_conjugate_moment_of_covariance (μ ν : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (hν : MemLp (fun x : Coordinates d => x) 2 ν)
    (hcov : coordinateCovariance μ = coordinateCovariance ν) (L K : Coordinates d →ₗ[ℝ] ℂ) :
    (∫ x, L x * conj (K x) ∂μ) = ∫ x, L x * conj (K x) ∂ν := by
  have h := complex_linear_pair_moment_of_covariance μ ν hμ hν hcov L
    ((Complex.conjCLE : ℂ →ₗ[ℝ] ℂ).comp K)
  simpa [LinearMap.comp_apply] using h

theorem complex_linear_square_moment_of_covariance (μ ν : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (hν : MemLp (fun x : Coordinates d => x) 2 ν)
    (hcov : coordinateCovariance μ = coordinateCovariance ν) (L : Coordinates d →ₗ[ℝ] ℂ) :
    (∫ x, ‖L x‖ ^ 2 ∂μ) = ∫ x, ‖L x‖ ^ 2 ∂ν := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [norm_sq_as_mul_conj]
  exact complex_linear_conjugate_moment_of_covariance μ ν hμ hν hcov L L

end EllipticLaw
