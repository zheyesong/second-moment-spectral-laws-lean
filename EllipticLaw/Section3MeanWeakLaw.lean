module

public import EllipticLaw.Section3Theorem
public import EllipticLaw.Appendix.BoundedLipschitzWeakConvergence

/-! # The bounded-Lipschitz conclusion at the end of Section 3

The almost-sure weak law gives almost-sure convergence in bounded-Lipschitz
distance. Its uniform bound by two and its measurability then give convergence
in mean, for every coupling of the prescribed matrix marginals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem almostSure_boundedLipschitz_ellipticLaw_proved
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n+1))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ellipticMeasure P.tau))
      atTop (nhds 0) := by
  letI : IsProbabilityMeasure (ellipticMeasure P.tau) :=
    ellipticMeasure_probability (τ := P.tau) P.tau_lt_one
  let ν : ProbabilityMeasure ℂ := (ellipticMeasure P.tau).toProbabilityMeasure
  filter_upwards [almostSureEllipticLaw_proved P D S Ω μ X hX hLaw] with ω hω
  have hw : Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa only [] using! hω f
  simpa only [] using! boundedLipschitzDist_tendsto_zero_of_weak hw

theorem mean_boundedLipschitz_ellipticLaw_proved
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S.S n)) (sampleMeasure P D (n+1))) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ellipticMeasure P.tau) ∂μ)
      atTop (nhds 0) := by
  letI : IsProbabilityMeasure (ellipticMeasure P.tau) :=
    ellipticMeasure_probability (τ := P.tau) P.tau_lt_one
  let ν : ProbabilityMeasure ℂ := (ellipticMeasure P.tau).toProbabilityMeasure
  have hm (n : ℕ) : Measurable (fun ω =>
      boundedLipschitzDist (empiricalEigenvalueMeasure (X n ω)) (ellipticMeasure P.tau)) :=
    by simpa only [Function.comp_def] using!
      (measurable_boundedLipschitzDist_empirical ν).comp (hX n)
  have hlim := almostSure_boundedLipschitz_ellipticLaw_proved P D S μ X hX hLaw
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (2:ℝ))
    (fun n => (hm n).aestronglyMeasurable) (integrable_const 2)
    (fun n => ae_of_all μ (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (boundedLipschitzDist_nonneg _ _)]
      exact boundedLipschitzDist_le_two _ _)) hlim
  simpa only [integral_zero] using! hh

end EllipticLaw
