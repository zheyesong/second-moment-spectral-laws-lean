module

public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Integrability from a uniform nonnegative fiber-integral bound -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_of_uniform_nonnegative_fibers {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : Ω × Ξ → ℝ}
    (hF : Measurable F) (hpos : ∀ p, 0 ≤ F p) (B : ℝ)
    (hfib : ∀ x, Integrable (fun y => F (x, y)) ν ∧ (∫ y, F (x, y) ∂ν) ≤ B) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ B := by
  have hnorm (x : Ω) : (∫ y, ‖F (x, y)‖ ∂ν) = ∫ y, F (x, y) ∂ν := by
    congr 1
    funext y
    exact Real.norm_of_nonneg (hpos (x, y))
  have hi : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂ν) μ := by
    apply (integrable_const B).mono_nonneg
      (hF.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all μ (fun x => integral_nonneg (fun y => norm_nonneg _)))
    exact ae_of_all μ (fun x => (hnorm x).trans_le (hfib x).2)
  have hfi : Integrable F (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all μ (fun x => (hfib x).1), hi⟩
  refine ⟨hfi, ?_⟩
  rw [integral_prod _ hfi]
  have hh := integral_mono_ae hfi.integral_prod_left (integrable_const B)
    (ae_of_all μ (fun x => (hfib x).2))
  simpa only [integral_const, probReal_univ, one_smul] using! hh

end EllipticLaw
