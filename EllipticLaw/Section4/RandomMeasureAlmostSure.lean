module

public import EllipticLaw.Section4.RandomMeasureComparison

/-! # Almost-sure comparison gives an equivalent deterministic weak limit criterion -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem ae_random_weak_iff_deterministic_weak {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (ν : ℕ → ProbabilityMeasure ℂ) (κ : ProbabilityMeasure ℂ)
    (hComp : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ))
      atTop (nhds 0)) :
    (∀ᵐ ω ∂m, Tendsto (fun n => μ n ω) atTop (nhds κ)) ↔ Tendsto ν atTop (nhds κ) := by
  constructor
  · intro hWeak
    obtain ⟨ω, hωComp, hωWeak⟩ := (hComp.and hWeak).exists
    apply weak_tendsto_of_boundedLipschitzDist_tendsto_zero
    apply squeeze_zero (fun n => boundedLipschitzDist_nonneg _ _)
      (fun n => show boundedLipschitzDist (ν n : Measure ℂ) (κ : Measure ℂ) ≤
        boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) + boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ) from by
        have hh := abs_boundedLipschitzDist_sub_le (μ n ω : Measure ℂ) (ν n : Measure ℂ) (κ : Measure ℂ)
        linarith [neg_le_abs (boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ) - boundedLipschitzDist (ν n : Measure ℂ) (κ : Measure ℂ))])
    simpa only [add_zero] using! hωComp.add (boundedLipschitzDist_tendsto_zero_of_weak hωWeak)
  · intro hWeak
    filter_upwards [hComp] with ω hω
    apply weak_tendsto_of_boundedLipschitzDist_tendsto_zero
    apply squeeze_zero (fun n => boundedLipschitzDist_nonneg _ _)
      (fun n => boundedLipschitzDist_triangle (μ n ω : Measure ℂ) (ν n : Measure ℂ) (κ : Measure ℂ))
    simpa only [add_zero] using! hω.add (boundedLipschitzDist_tendsto_zero_of_weak hWeak)

end EllipticLaw.Section4
