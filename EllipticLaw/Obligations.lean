module

public import EllipticLaw.Model
public import EllipticLaw.Matching
public import EllipticLaw.Section3

/-!
# Target propositions and intermediate interfaces

These are definitions of propositions, NOT theorems, axioms, or admitted proofs.
They make the original proof interfaces concrete and inspectable.
The final witnesses are proved in Section3Theorem.lean and the corresponding
pressure and comparison modules; these definitions do not represent remaining gaps.
No proved theorem in this project assumes one of these definitions implicitly.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Obligations

/-- The pointwise expected log-potential conclusion in the proof of Theorem 1.2,
in rotated coordinates. -/
def PointwiseExpectedPotential (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  P.tau = (P.rho : ℂ) →
  ∀ z ∉ focalSegment P.rho,
    Tendsto (fun n => ∫ ω,
      |normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z -
        horizontalEllipticPotential P.rho z|
      ∂sampleMeasure P D (n + 1)) atTop (nhds 0)

/-- Lemma 3.4, stated for the concrete finite matching partition. -/
def GaussianPressureLower (S : ProfileSequence) (ρ : ℝ) : Prop :=
  ∀ z ∉ focalSegment ρ,
    AsymptoticLower (fun n =>
      Real.log (matchingPartition (S.S n) (ρ : ℂ) z) / (n + 1))
      (2 * horizontalEllipticPotential ρ z)

/-- The asymptotic comparison (3.3), with the actual pair-law moment.
Proved by `EllipticLaw.gaussianReduction` in `GaussianReduction.lean`. -/
def GaussianReduction (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  P.tau = (P.rho : ℂ) →
  ∀ z ∉ focalSegment P.rho,
    Tendsto (fun n =>
      (Real.log (secondMoment (sampleMeasure P D (n + 1))
        (reciprocalMatrix P D (S.S n)) z) -
        Real.log (matchingPartition (S.S n) (P.rho : ℂ) z)) / (n + 1))
      atTop (nhds 0)

/-- The almost sure weak-convergence target under arbitrary coupling across
dimensions, including the rotation by half the argument of `τ`.
Each marginal has the canonical matrix law;
independence between different dimensions is deliberately not assumed. -/
def AlmostSureEllipticLaw (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
    (∀ n, Measurable (X n)) →
    (∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n + 1))) →
    ∀ᵐ ω ∂μ, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure (X n ω)) atTop
        (nhds (∫ z, f z ∂ellipticMeasure P.tau))

end EllipticLaw.Obligations
