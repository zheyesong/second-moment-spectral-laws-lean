module

public import EllipticLaw.Examples
public import EllipticLaw.Appendix.RealGaussianLaws
public import EllipticLaw.Section3ComplexPotentials

/-! # Real elliptic Gaussian examples with nonzero conjugate covariance -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realGaussian_almostSure_ellipticLaw (ρ : ℝ) (hρ : |ρ| < 1) (S : ProfileSequence) :
    ∀ᵐ ω ∂sequenceSampleMeasure (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw,
      ∀ f : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure
          (canonicalMatrixSequence (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw S n ω))
          atTop (nhds (∫ z, f z ∂ellipticMeasure (ρ:ℂ))) := by
  simpa only [realGaussianPairLaw_tau] using
    canonical_almostSure_ellipticLaw_proved (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw S

theorem realGaussian_mean_boundedLipschitz_ellipticLaw
    (ρ : ℝ) (hρ : |ρ| < 1) (S : ProfileSequence) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure
        (reciprocalMatrix (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw (S.S n) ω))
        (ellipticMeasure (ρ:ℂ)) ∂sampleMeasure (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw (n+1))
      atTop (nhds 0) := by
  simpa only [realGaussianPairLaw_tau] using
    canonical_mean_boundedLipschitz_ellipticLaw_proved
      (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw S

theorem realGaussian_expectedPotential_tendsto
    (ρ : ℝ) (hρ : |ρ| < 1) (S : ProfileSequence) (z : ℂ)
    (hz : z∉rotatedFocalSegment (ρ:ℂ)) :
    Tendsto (fun n => ∫ ω,
      |normalizedLogDet (reciprocalMatrix (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw (S.S n) ω) z-
        (∫ v, Real.log ‖z-v‖ ∂ellipticMeasure (ρ:ℂ))|
      ∂sampleMeasure (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw (n+1))
      atTop (nhds 0) := by
  have hz' : z∉rotatedFocalSegment (realGaussianPairLaw ρ hρ).tau := by
    rwa [realGaussianPairLaw_tau]
  simpa only [realGaussianPairLaw_tau] using
    expected_complexPotential_tendsto_proved (realGaussianPairLaw ρ hρ) realGaussianDiagonalLaw S z hz'

end EllipticLaw
