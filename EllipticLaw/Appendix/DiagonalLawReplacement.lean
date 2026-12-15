module

public import EllipticLaw.Appendix.CovariancePreservation
public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.5: replace the diagonal coordinate law with its covariance unchanged -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def DiagonalLaw.withCovarianceLaw (D : DiagonalLaw) (μ : Measure (Coordinates D.dim))
    (hprob : IsProbabilityMeasure μ) (hdensity : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (hLp : MemLp (fun x : Coordinates D.dim => x) 2 μ)
    (hcenter : (∫ x : Coordinates D.dim, x ∂μ) = 0)
    (hcov : coordinateCovariance μ = coordinateCovariance D.law) : DiagonalLaw := by
  have := hprob
  have hL := hLp.continuousLinearMap_comp D.label.toContinuousLinearMap
  refine {
    dim := D.dim
    dim_pos := D.dim_pos
    dim_le_two := D.dim_le_two
    law := μ
    probability := hprob
    label := D.label
    faithful := D.faithful
    bounded_density := hdensity
    integrable_label := hL.integrable (by norm_num)
    centered := ?_
    square_integrable := memLp_norm_square_integrable hL
    variance := ?_
  }
  · have h := D.label.toContinuousLinearMap.integral_comp_comm (hLp.integrable (by norm_num))
    rw [hcenter, map_zero] at h
    exact h
  · rw [complex_linear_square_moment_of_covariance μ D.law hLp D.memLp_coordinates hcov D.label, D.variance]

end EllipticLaw
