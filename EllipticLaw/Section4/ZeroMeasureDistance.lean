module

public import EllipticLaw.Section4.ZeroMeasureMeasurability
public import EllipticLaw.Appendix.BoundedLipschitzWeakConvergence

/-! # The bounded-Lipschitz distance for the actual phase-polynomial zero measure -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem continuous_boundedLipschitzDist_zeroMeasure (w : PermutationPhases ι)
    (ν : ProbabilityMeasure ℂ) : Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ =>
      boundedLipschitzDist (zeroMeasure w p.1 p.2) (ν : Measure ℂ)) :=
  (continuous_boundedLipschitzDist_right ν).comp (zeroProbabilityMeasure_continuous w)

theorem measurable_boundedLipschitzDist_zeroMeasure (w : PermutationPhases ι)
    (ν : ProbabilityMeasure ℂ) : Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ =>
      boundedLipschitzDist (zeroMeasure w p.1 p.2) (ν : Measure ℂ)) :=
  (continuous_boundedLipschitzDist_zeroMeasure w ν).measurable

theorem random_boundedLipschitzDist_zeroMeasure_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (w : PermutationPhases ι)
    {a : Ω → ι → ℂ} {X : Ω → Matrix ι ι ℂ} (ha : Measurable a) (hX : Measurable X)
    (ν : ProbabilityMeasure ℂ) : Integrable (fun ω =>
      boundedLipschitzDist (zeroMeasure w (a ω) (X ω)) (ν : Measure ℂ)) μ := by
  have hPair : Measurable (fun ω => (a ω, X ω)) := ha.prodMk hX
  have hm : Measurable (fun ω => boundedLipschitzDist (zeroMeasure w (a ω) (X ω)) (ν : Measure ℂ)) := by
    change Measurable ((fun p : (ι → ℂ) × Matrix ι ι ℂ =>
      boundedLipschitzDist (zeroMeasure w p.1 p.2) (ν : Measure ℂ)) ∘ (fun ω => (a ω, X ω)))
    exact (measurable_boundedLipschitzDist_zeroMeasure w ν).comp hPair
  apply (integrable_const (2 : ℝ)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ (fun ω => boundedLipschitzDist_nonneg _ _))
  exact ae_of_all _ (fun ω => boundedLipschitzDist_le_two _ _)

end EllipticLaw.Section4
