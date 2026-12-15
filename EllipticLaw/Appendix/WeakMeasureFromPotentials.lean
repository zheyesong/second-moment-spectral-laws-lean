module

public import EllipticLaw.Appendix.CompactTestFromPotentials
public import EllipticLaw.Appendix.WeakLimitFromCompactTests

/-! # Local L1 logarithmic-potential convergence implies weak convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bounded_test_tendsto_of_local_potentials
    (μ : ℕ → Measure ℂ) (ν : Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂μ n, ‖w‖ ≤ B) (hν : ∃ B : ℝ, ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hKernelμ : ∀ (n : ℕ) (z : ℂ), Integrable (fun w => Real.log ‖z - w‖) (μ n))
    (hKernelν : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) ν)
    (hlocal : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |measureLogPotential (μ n) z - measureLogPotential ν z|) atTop (nhds 0)) :
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ w, f w ∂μ n) atTop (nhds (∫ w, f w ∂ν)) := by
  obtain ⟨B, hB⟩ := hν
  intro f
  apply bounded_test_tendsto_of_compact_tests μ ν hB _ f
  intro φ hφ hsupport
  exact continuous_compact_test_tendsto_of_local_potentials μ ν hμ ⟨B, hB⟩
    hKernelμ hKernelν hlocal φ hφ hsupport

end EllipticLaw
