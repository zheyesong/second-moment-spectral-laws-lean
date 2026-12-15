module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Transport of a density by a measurable equivalence -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hge : Measurable (fun x => g (e x)) := hg.comp e.measurable
  have hfe : Measurable (fun y => f (e.symm y)) := hf.comp e.symm.measurable
  rw [lintegral_map hg e.measurable,
    lintegral_withDensity_eq_lintegral_mul μ hf hge,
    lintegral_withDensity_eq_lintegral_mul _ hfe hg]
  change (∫⁻ x, f x * g (e x) ∂μ) =
    ∫⁻ y, f (e.symm y) * g y ∂Measure.map e μ
  have hprod : Measurable (fun y => f (e.symm y) * g y) := hfe.mul hg
  rw [lintegral_map hprod e.measurable]
  simp only [e.symm_apply_apply]

end EllipticLaw
