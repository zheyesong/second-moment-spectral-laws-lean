module

public import EllipticLaw.Section4.EventualTightness

/-! # The deterministic local-pressure criterion conditional on potential comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem potential_pressure_local_L1_criterion (p : ℕ → ℂ → ℝ)
    (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (μ n)) T) atTop (nhds 0)) :
    Tendsto μ atTop (nhds ν) ↔ TendstoPlanarLocalL1 p (measureLogPotential ν) := by
  have hU (n : ℕ) : PlanarLocallyIntegrable (measureLogPotential (μ n)) :=
    logmoment_measureLogPotential_local_integrable (μ n : Measure ℂ) (hLogμ n)
  have hV : PlanarLocallyIntegrable (measureLogPotential ν) :=
    logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν
  constructor
  · intro hWeak
    exact tendstoPlanarLocalL1_of_triangle p (fun n => measureLogPotential (μ n))
      (measureLogPotential ν) hp hU hV hApprox
      (weak_localPotentialDistance_tendsto_of_log_tails μ ν hWeak hLogμ hLogν hTail)
  · intro hLocal
    apply (weak_iff_localPotentialDistance_of_logarithmic_tails μ ν hLogμ hLogν hTail).mpr
    apply tendstoPlanarLocalL1_of_triangle (fun n => measureLogPotential (μ n)) p (measureLogPotential ν)
      hU hp hV _ hLocal
    intro T
    simpa only [planarLocalDistance_symm] using! hApprox T

theorem permanent_pressure_local_L1_criterion (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (μ n) T) atTop (nhds 0)) :
    Tendsto μ atTop (nhds ν) ↔ TendstoPlanarLocalL1
      (fun n => permanentPressure (S.S n) (a n)) (measureLogPotential ν) := by
  apply potential_pressure_local_L1_criterion _ _ μ ν hLogμ hLogν hTail hApprox
  intro n T
  exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
    (Metric.closedBall_subset_ball (by linarith))

end EllipticLaw.Section4
