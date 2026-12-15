module

public import EllipticLaw.Section3MeanWeakLaw
public import Mathlib.Probability.ProductMeasure

/-! # A concrete joint realization and the canonical mean weak law

The main theorem permits every coupling across dimensions. Here a countable
product realizes one such coupling and gives the mean bounded-Lipschitz limit
directly as integrals against the finite-dimensional sampling laws.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev SequenceSampleSpace (P : PairLaw) (D : DiagonalLaw) :=
  (n : ℕ) → SampleSpace P D (n+1)

def sequenceSampleMeasure (P : PairLaw) (D : DiagonalLaw) : Measure (SequenceSampleSpace P D) :=
  Measure.infinitePi (fun n => sampleMeasure P D (n+1))

instance sequenceSampleMeasure_probability (P : PairLaw) (D : DiagonalLaw) :
    IsProbabilityMeasure (sequenceSampleMeasure P D) := by
  unfold sequenceSampleMeasure
  infer_instance

def canonicalMatrixSequence (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (n : ℕ) (ω : SequenceSampleSpace P D) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  reciprocalMatrix P D (S.S n) (ω n)

theorem canonicalMatrixSequence_measurable (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (n : ℕ) : Measurable (canonicalMatrixSequence P D S n) :=
  (reciprocalMatrix_continuous P D (S.S n)).measurable.comp (measurable_pi_apply n)

theorem canonicalMatrixSequence_law (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (n : ℕ) :
    Measure.map (canonicalMatrixSequence P D S n) (sequenceSampleMeasure P D)=
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n+1)) := by
  change Measure.map ((reciprocalMatrix P D (S.S n)) ∘ Function.eval n)
    (Measure.infinitePi (fun k => sampleMeasure P D (k+1)))= _
  rw [← Measure.map_map (reciprocalMatrix_continuous P D (S.S n)).measurable
    (measurable_pi_apply n),Measure.infinitePi_map_eval]

theorem canonical_almostSure_ellipticLaw_proved
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) :
    ∀ᵐ ω ∂sequenceSampleMeasure P D, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure (canonicalMatrixSequence P D S n ω))
      atTop (nhds (∫ z, f z ∂ellipticMeasure P.tau)) :=
  almostSureEllipticLaw_proved P D S (SequenceSampleSpace P D) (sequenceSampleMeasure P D)
    (canonicalMatrixSequence P D S) (canonicalMatrixSequence_measurable P D S)
    (canonicalMatrixSequence_law P D S)

theorem canonical_mean_boundedLipschitz_ellipticLaw_proved
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure (reciprocalMatrix P D (S.S n) ω))
        (ellipticMeasure P.tau) ∂sampleMeasure P D (n+1)) atTop (nhds 0) := by
  have hlim := mean_boundedLipschitz_ellipticLaw_proved P D S (sequenceSampleMeasure P D)
    (canonicalMatrixSequence P D S) (canonicalMatrixSequence_measurable P D S)
    (canonicalMatrixSequence_law P D S)
  convert hlim using 1
  funext n
  letI : IsProbabilityMeasure (ellipticMeasure P.tau) :=
    ellipticMeasure_probability (τ := P.tau) P.tau_lt_one
  let ν : ProbabilityMeasure ℂ := (ellipticMeasure P.tau).toProbabilityMeasure
  have hm := (measurable_boundedLipschitzDist_empirical ν).comp
    (reciprocalMatrix_continuous P D (S.S n)).measurable
  have hh := integral_comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun k => sampleMeasure P D (k+1)) n)
    hm.aestronglyMeasurable
  simpa only [canonicalMatrixSequence,Function.comp_def] using! hh.symm

end EllipticLaw
