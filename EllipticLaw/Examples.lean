module

public import EllipticLaw.CanonicalMatrixSequence
public import EllipticLaw.Appendix.GaussianReferenceLaw
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Direct examples of the Section 3 theorem

The uniform variance profile supplies a completely explicit profile sequence.
The Gaussian examples instantiate all law assumptions, including for nonreal
elliptic covariance, and use the actual canonical random matrices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def uniformProfileSequence : ProfileSequence where
  S n _ _ := 1/((n:ℝ)+1)
  stochastic n := by
    constructor
    · intro i j
      positivity
    · intro i j
      rfl
    · intro i
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
        Nat.cast_one]
      field_simp
  epsilon n := 1/((n:ℝ)+1)
  entry_le _ _ _ := le_rfl
  vanishing := tendsto_one_div_add_atTop_nhds_zero_nat

theorem uniformProfile_almostSure_ellipticLaw (P : PairLaw) (D : DiagonalLaw) :
    ∀ᵐ ω ∂sequenceSampleMeasure P D, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure
        (canonicalMatrixSequence P D uniformProfileSequence n ω)) atTop
        (nhds (∫ z, f z ∂ellipticMeasure P.tau)) :=
  canonical_almostSure_ellipticLaw_proved P D uniformProfileSequence

theorem gaussian_uniformProfile_almostSure_ellipticLaw
    (τ : ℂ) (hτ : ‖τ‖ < 1) :
    ∀ᵐ ω ∂sequenceSampleMeasure (gaussianReferencePairLaw τ hτ) gaussianDiagonalLaw,
      ∀ f : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure
          (canonicalMatrixSequence (gaussianReferencePairLaw τ hτ) gaussianDiagonalLaw
            uniformProfileSequence n ω)) atTop (nhds (∫ z, f z ∂ellipticMeasure τ)) := by
  simpa only [gaussianReferencePairLaw_tau] using
    uniformProfile_almostSure_ellipticLaw (gaussianReferencePairLaw τ hτ) gaussianDiagonalLaw

theorem gaussian_uniformProfile_mean_boundedLipschitz_ellipticLaw
    (τ : ℂ) (hτ : ‖τ‖ < 1) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure
        (reciprocalMatrix (gaussianReferencePairLaw τ hτ) gaussianDiagonalLaw
          (uniformProfileSequence.S n) ω)) (ellipticMeasure τ)
        ∂sampleMeasure (gaussianReferencePairLaw τ hτ) gaussianDiagonalLaw (n+1))
      atTop (nhds 0) := by
  simpa only [gaussianReferencePairLaw_tau] using
    canonical_mean_boundedLipschitz_ellipticLaw_proved
      (gaussianReferencePairLaw τ hτ) gaussianDiagonalLaw uniformProfileSequence

end EllipticLaw
