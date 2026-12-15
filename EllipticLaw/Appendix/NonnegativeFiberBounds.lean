module

public import EllipticLaw.Appendix.FiniteFiberIntegral

/-! # Integrable nonnegative fibers with an integrable outer majorant -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_nonnegative_prod_of_integrable_fiber_bound {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    [SigmaFinite μ] [SigmaFinite ν] {F : Ω × Ξ → ℝ}
    (hF : Measurable F) (hpos : ∀ p, 0 ≤ F p) (B : Ω → ℝ) (hB : Integrable B μ)
    (hfib : ∀ᵐ x ∂μ, Integrable (fun y => F (x, y)) ν ∧ (∫ y, F (x, y) ∂ν) ≤ B x) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ ∫ x, B x ∂μ := by
  have hnorm (x : Ω) : (∫ y, ‖F (x, y)‖ ∂ν) = ∫ y, F (x, y) ∂ν := by
    congr 1
    funext y
    exact Real.norm_of_nonneg (hpos (x, y))
  have hi : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂ν) μ := by
    apply hB.mono_nonneg
      (hF.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all μ (fun x => integral_nonneg (fun y => norm_nonneg _)))
    filter_upwards [hfib] with x hx
    exact (hnorm x).trans_le hx.2
  have hfi : Integrable F (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨hfib.mono (fun _ hx => hx.1), hi⟩
  refine ⟨hfi, ?_⟩
  rw [integral_prod _ hfi]
  exact integral_mono_ae hfi.integral_prod_left hB (hfib.mono (fun _ hx => hx.2))

end EllipticLaw
