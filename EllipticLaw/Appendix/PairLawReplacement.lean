module

public import EllipticLaw.Appendix.CovariancePreservation
public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.5: replace the coordinate law while retaining the original pair data -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.withCovarianceLaw (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hprob : IsProbabilityMeasure μ)
    (hdensity : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (hLp : MemLp (fun x : Coordinates P.dim => x) 2 μ)
    (hcenter : (∫ x : Coordinates P.dim, x ∂μ) = 0)
    (hmixed : MemLp (fun x => P.U x * P.V x) 2 μ)
    (hcov : coordinateCovariance μ = coordinateCovariance P.law) : PairLaw := by
  have := hprob
  have hU := hLp.continuousLinearMap_comp P.U.toContinuousLinearMap
  have hV := hLp.continuousLinearMap_comp P.V.toContinuousLinearMap
  refine {
    dim := P.dim
    dim_pos := P.dim_pos
    dim_le_four := P.dim_le_four
    law := μ
    probability := hprob
    U := P.U
    V := P.V
    faithful := P.faithful
    bounded_density := hdensity
    integrable_U := hU.integrable (by norm_num)
    integrable_V := hV.integrable (by norm_num)
    centered_U := ?_
    centered_V := ?_
    square_integrable_U := memLp_norm_square_integrable hU
    square_integrable_V := memLp_norm_square_integrable hV
    variance_U := ?_
    variance_V := ?_
    mixed_integrable := memLp_norm_square_integrable hmixed
    tau_lt_one := ?_
    kappa_lt_one := ?_
  }
  · have h := P.U.toContinuousLinearMap.integral_comp_comm (hLp.integrable (by norm_num))
    rw [hcenter, map_zero] at h
    exact h
  · have h := P.V.toContinuousLinearMap.integral_comp_comm (hLp.integrable (by norm_num))
    rw [hcenter, map_zero] at h
    exact h
  · rw [complex_linear_square_moment_of_covariance μ P.law hLp P.memLp_coordinates hcov P.U, P.variance_U]
  · rw [complex_linear_square_moment_of_covariance μ P.law hLp P.memLp_coordinates hcov P.V, P.variance_V]
  · rw [complex_linear_pair_moment_of_covariance μ P.law hLp P.memLp_coordinates hcov P.U P.V]
    exact P.tau_lt_one
  · rw [complex_linear_conjugate_moment_of_covariance μ P.law hLp P.memLp_coordinates hcov P.U P.V]
    exact P.kappa_lt_one

theorem PairLaw.withCovarianceLaw_dim (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hprob : IsProbabilityMeasure μ) (hdensity : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (hLp : MemLp (fun x : Coordinates P.dim => x) 2 μ) (hcenter : (∫ x : Coordinates P.dim, x ∂μ) = 0)
    (hmixed : MemLp (fun x => P.U x * P.V x) 2 μ) (hcov : coordinateCovariance μ = coordinateCovariance P.law) :
    (P.withCovarianceLaw μ hprob hdensity hLp hcenter hmixed hcov).dim = P.dim := rfl

theorem PairLaw.withCovarianceLaw_tau (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hprob : IsProbabilityMeasure μ) (hdensity : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (hLp : MemLp (fun x : Coordinates P.dim => x) 2 μ) (hcenter : (∫ x : Coordinates P.dim, x ∂μ) = 0)
    (hmixed : MemLp (fun x => P.U x * P.V x) 2 μ) (hcov : coordinateCovariance μ = coordinateCovariance P.law) :
    (P.withCovarianceLaw μ hprob hdensity hLp hcenter hmixed hcov).tau = P.tau := by
  exact complex_linear_pair_moment_of_covariance μ P.law hLp P.memLp_coordinates hcov P.U P.V

theorem PairLaw.withCovarianceLaw_kappa (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hprob : IsProbabilityMeasure μ) (hdensity : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (hLp : MemLp (fun x : Coordinates P.dim => x) 2 μ) (hcenter : (∫ x : Coordinates P.dim, x ∂μ) = 0)
    (hmixed : MemLp (fun x => P.U x * P.V x) 2 μ) (hcov : coordinateCovariance μ = coordinateCovariance P.law) :
    (P.withCovarianceLaw μ hprob hdensity hLp hcenter hmixed hcov).kappa = P.kappa := by
  exact complex_linear_conjugate_moment_of_covariance μ P.law hLp P.memLp_coordinates hcov P.U P.V

end EllipticLaw
