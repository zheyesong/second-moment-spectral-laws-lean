module

public import EllipticLaw.Appendix.RealSubspaceSampling
public import EllipticLaw.CanonicalMatrixSequence
public import EllipticLaw.Section3ComplexPotentials

/-! # Section 3 directly for laws on the paper's real support subspaces

The random matrices in these conclusions use the original subspace samples.
The exact coordinate-law correspondence transfers the already proved theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem almostSureEllipticLaw_realSubspaces
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (S : ProfileSequence)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ=
      Measure.map (realSubspaceReciprocalMatrix P D (S.S n)) (realSubspaceSampleMeasure P D (n+1))) :
    ∀ᵐ ω ∂μ, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure (X n ω)) atTop
        (nhds (∫ z, f z ∂ellipticMeasure P.tau)) := by
  have hLaw' (n : ℕ) : Measure.map (X n) μ=
      Measure.map (reciprocalMatrix P.toPairLaw D.toDiagonalLaw (S.S n))
        (sampleMeasure P.toPairLaw D.toDiagonalLaw (n+1)) :=
    (hLaw n).trans (realSubspaceReciprocalMatrix_law P D (S.S n))
  simpa only [RealSubspacePairLaw.toPairLaw_tau] using!
    almostSureEllipticLaw_proved P.toPairLaw D.toDiagonalLaw S Ω μ X hX hLaw'

theorem mean_boundedLipschitz_ellipticLaw_realSubspaces
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (S : ProfileSequence)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ=
      Measure.map (realSubspaceReciprocalMatrix P D (S.S n)) (realSubspaceSampleMeasure P D (n+1))) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ellipticMeasure P.tau) ∂μ)
      atTop (nhds 0) := by
  have hLaw' (n : ℕ) : Measure.map (X n) μ=
      Measure.map (reciprocalMatrix P.toPairLaw D.toDiagonalLaw (S.S n))
        (sampleMeasure P.toPairLaw D.toDiagonalLaw (n+1)) :=
    (hLaw n).trans (realSubspaceReciprocalMatrix_law P D (S.S n))
  simpa only [RealSubspacePairLaw.toPairLaw_tau] using!
    mean_boundedLipschitz_ellipticLaw_proved P.toPairLaw D.toDiagonalLaw S μ X hX hLaw'

theorem canonical_mean_boundedLipschitz_ellipticLaw_realSubspaces
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (S : ProfileSequence) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure (realSubspaceReciprocalMatrix P D (S.S n) ω))
        (ellipticMeasure P.tau) ∂realSubspaceSampleMeasure P D (n+1)) atTop (nhds 0) := by
  have hlim := canonical_mean_boundedLipschitz_ellipticLaw_proved P.toPairLaw D.toDiagonalLaw S
  rw [RealSubspacePairLaw.toPairLaw_tau] at hlim
  convert hlim using 1
  funext n
  letI : IsProbabilityMeasure (ellipticMeasure P.tau) :=
    ellipticMeasure_probability (τ := P.tau) P.tau_lt_one
  let ν := (ellipticMeasure P.tau).toProbabilityMeasure
  have hm := (measurable_boundedLipschitzDist_empirical ν).comp
    (reciprocalMatrix_continuous P.toPairLaw D.toDiagonalLaw (S.S n)).measurable
  have hh := integral_comp_measurePreserving (realSubspaceSampleCoordinates_measurePreserving P D (n+1))
    hm.aestronglyMeasurable
  simpa only [Function.comp_def,realSubspaceReciprocalMatrix_coordinates] using! hh

theorem expected_complexPotential_tendsto_realSubspaces
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (S : ProfileSequence)
    (z : ℂ) (hz : z∉rotatedFocalSegment P.tau) :
    Tendsto (fun n => ∫ ω,
      |normalizedLogDet (realSubspaceReciprocalMatrix P D (S.S n) ω) z-
        (∫ v, Real.log ‖z-v‖ ∂ellipticMeasure P.tau)| ∂realSubspaceSampleMeasure P D (n+1))
      atTop (nhds 0) := by
  have hz' : z∉rotatedFocalSegment P.toPairLaw.tau := by
    rwa [RealSubspacePairLaw.toPairLaw_tau]
  have hlim := expected_complexPotential_tendsto_proved P.toPairLaw D.toDiagonalLaw S z hz'
  rw [RealSubspacePairLaw.toPairLaw_tau] at hlim
  convert hlim using 1
  funext n
  have hm : Measurable (fun ω =>
      normalizedLogDet (reciprocalMatrix P.toPairLaw D.toDiagonalLaw (S.S n) ω) z) := by
    unfold normalizedLogDet
    exact (reciprocalDeterminant_continuous P.toPairLaw D.toDiagonalLaw (S.S n) z).measurable.norm.log.div_const _
  have hg : Measurable (fun ω =>
      |normalizedLogDet (reciprocalMatrix P.toPairLaw D.toDiagonalLaw (S.S n) ω) z-
        (∫ v, Real.log ‖z-v‖ ∂ellipticMeasure P.tau)|) := (hm.sub measurable_const).abs
  have hh := integral_comp_measurePreserving (realSubspaceSampleCoordinates_measurePreserving P D (n+1))
    hg.aestronglyMeasurable
  simpa only [realSubspaceReciprocalMatrix_coordinates] using! hh

end EllipticLaw
