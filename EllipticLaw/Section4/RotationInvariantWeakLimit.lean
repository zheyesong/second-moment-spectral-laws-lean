module

public import EllipticLaw.Section4.ScalarPressureComparison

/-! # Rotation invariance is preserved under weak convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem rotationInvariant_of_weak_tendsto (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ)) (hWeak : Tendsto μ atTop (nhds ν)) :
    RotationInvariant (ν : Measure ℂ) := by
  intro u hu
  have hMap : Continuous (fun w : ℂ => u * w) := by fun_prop
  have hMapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hWeak hMap
  have hId (n : ℕ) : (μ n).map (fun w => u * w) = μ n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hRot n u hu
  have hOriginal : Tendsto (fun n => (μ n).map (fun w => u * w)) atTop (nhds ν) := by
    simpa only [hId] using! hWeak
  exact congrArg (fun κ : ProbabilityMeasure ℂ => (κ : Measure ℂ)) (tendsto_nhds_unique hMapped hOriginal)

end EllipticLaw.Section4
