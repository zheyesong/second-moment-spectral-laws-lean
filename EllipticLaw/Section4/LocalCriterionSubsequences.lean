module

public import EllipticLaw.Section4.PotentialPressureCriterion

/-! # The local criterion and logarithmic tails pass to subsequences -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem UniformLogarithmicTails.comp_strictMono {μ : ℕ → Measure ℂ}
    (hTail : UniformLogarithmicTails μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    UniformLogarithmicTails (μ ∘ φ) := by
  intro η hη
  obtain ⟨r, hr, hN⟩ := hTail η hη
  exact ⟨r, hr, hφ.tendsto_atTop.eventually hN⟩

theorem TendstoPlanarLocalL1.comp_strictMono {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (h : TendstoPlanarLocalL1 f g) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoPlanarLocalL1 (f ∘ φ) g := fun T => (h T).comp hφ.tendsto_atTop

theorem potential_comparison_subsequence_limit (p : ℕ → ℂ → ℝ)
    (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (μ : ℕ → ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (μ n)) T) atTop (nhds 0))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g) (hLocal : TendstoPlanarLocalL1 p g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto (μ ∘ φ) atTop (nhds ν)) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧ g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν := by
  have hTailφ := hTail.comp_strictMono hφ
  have hLogν := weak_limit_logmoment_integrable (μ ∘ φ) ν hWeak (fun n => hLogμ (φ n)) hTailφ
  have hApproxφ : ∀ T, Tendsto (fun n => planarLocalDistance (p (φ n)) (measureLogPotential (μ (φ n))) T)
      atTop (nhds 0) := fun T => (hApprox T).comp hφ.tendsto_atTop
  have hU := (potential_pressure_local_L1_criterion (p ∘ φ) (fun n => hp (φ n)) (μ ∘ φ) ν
    (fun n => hLogμ (φ n)) hLogν hTailφ hApproxφ).mp hWeak
  exact ⟨hLogν, tendstoPlanarLocalL1_unique (p ∘ φ) g (measureLogPotential ν)
    (fun n => hp (φ n)) hg (logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν)
    (hLocal.comp_strictMono hφ) hU⟩

end EllipticLaw.Section4
