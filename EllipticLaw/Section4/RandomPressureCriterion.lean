module

public import EllipticLaw.Section4.RandomMeasureAlmostSure

/-! # The local pressure criterion transferred to random measures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem random_pressure_inProbability_criterion {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (hμ : ∀ n (κ : ProbabilityMeasure ℂ), Measurable (fun ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ)))
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) ∂m) atTop (nhds 0))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hTail : UniformLogarithmicTails (fun n => (ν n : Measure ℂ)))
    (p : ℕ → ℂ → ℝ) (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (ν n)) T) atTop (nhds 0)) :
    (∃ κ : ProbabilityMeasure ℂ, TendstoInMeasure m
      (fun n ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ)) atTop (fun _ => 0)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1 p g := by
  have hExists : (∃ κ : ProbabilityMeasure ℂ, TendstoInMeasure m
      (fun n ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ)) atTop (fun _ => 0)) ↔
      ∃ κ : ProbabilityMeasure ℂ, Tendsto ν atTop (nhds κ) := by
    constructor
    · rintro ⟨κ, hκ⟩
      exact ⟨κ, (random_weak_inProbability_iff_deterministic_weak m μ hμ ν κ hComp).mp hκ⟩
    · rintro ⟨κ, hκ⟩
      exact ⟨κ, (random_weak_inProbability_iff_deterministic_weak m μ hμ ν κ hComp).mpr hκ⟩
  exact hExists.trans (exists_weak_limit_iff_exists_local_pressure_limit p hp ν hLog hTail hApprox)

theorem random_pressure_almostSure_criterion {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hComp : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ)) atTop (nhds 0))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hTail : UniformLogarithmicTails (fun n => (ν n : Measure ℂ)))
    (p : ℕ → ℂ → ℝ) (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (ν n)) T) atTop (nhds 0)) :
    (∃ κ : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => μ n ω) atTop (nhds κ)) ↔
      ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1 p g := by
  have hExists : (∃ κ : ProbabilityMeasure ℂ, ∀ᵐ ω ∂m, Tendsto (fun n => μ n ω) atTop (nhds κ)) ↔
      ∃ κ : ProbabilityMeasure ℂ, Tendsto ν atTop (nhds κ) := by
    constructor
    · rintro ⟨κ, hκ⟩
      exact ⟨κ, (ae_random_weak_iff_deterministic_weak m μ ν κ hComp).mp hκ⟩
    · rintro ⟨κ, hκ⟩
      exact ⟨κ, (ae_random_weak_iff_deterministic_weak m μ ν κ hComp).mpr hκ⟩
  exact hExists.trans (exists_weak_limit_iff_exists_local_pressure_limit p hp ν hLog hTail hApprox)

end EllipticLaw.Section4
