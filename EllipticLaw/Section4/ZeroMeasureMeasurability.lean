module

public import EllipticLaw.Section4.ZeroMeasureContinuity
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Measurability of the actual random zero counting measure -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem zeroMeasure_open_lowerSemicontinuous (w : PermutationPhases ι)
    {U : Set ℂ} (hU : IsOpen U) :
    LowerSemicontinuous (fun p : (ι → ℂ) × Matrix ι ι ℂ => zeroMeasure w p.1 p.2 U) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (zeroProbabilityMeasure_continuous w).continuousAt.tendsto hU

theorem zeroMeasure_measurable (w : PermutationPhases ι) :
    Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ => zeroMeasure w p.1 p.2) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  exact (zeroMeasure_open_lowerSemicontinuous w hU).measurable

theorem zeroProbabilityMeasure_measurable (w : PermutationPhases ι) :
    Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ => zeroProbabilityMeasure w p.1 p.2) := by
  change Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ =>
    (⟨zeroMeasure w p.1 p.2, inferInstance⟩ : {μ : Measure ℂ // IsProbabilityMeasure μ}))
  exact (zeroMeasure_measurable w).subtype_mk

theorem random_zeroMeasure_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : PermutationPhases ι) {a : Ω → ι → ℂ} {X : Ω → Matrix ι ι ℂ}
    (ha : Measurable a) (hX : Measurable X) : Measurable (fun ω => zeroMeasure w (a ω) (X ω)) := by
  have hPair : Measurable (fun ω => (a ω, X ω)) := ha.prodMk hX
  change Measurable ((fun p : (ι → ℂ) × Matrix ι ι ℂ => zeroMeasure w p.1 p.2) ∘
    (fun ω => (a ω, X ω)))
  exact (zeroMeasure_measurable w).comp hPair

theorem random_zeroProbabilityMeasure_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : PermutationPhases ι) {a : Ω → ι → ℂ} {X : Ω → Matrix ι ι ℂ}
    (ha : Measurable a) (hX : Measurable X) : Measurable (fun ω => zeroProbabilityMeasure w (a ω) (X ω)) := by
  have hPair : Measurable (fun ω => (a ω, X ω)) := ha.prodMk hX
  change Measurable ((fun p : (ι → ℂ) × Matrix ι ι ℂ => zeroProbabilityMeasure w p.1 p.2) ∘
    (fun ω => (a ω, X ω)))
  exact (zeroProbabilityMeasure_measurable w).comp hPair

end EllipticLaw.Section4
