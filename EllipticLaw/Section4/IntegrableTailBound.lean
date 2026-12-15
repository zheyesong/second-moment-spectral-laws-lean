module

public import EllipticLaw.Appendix.ExponentialTailIntegral

/-! # An integrable tail envelope controls a nonnegative random variable -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem integrable_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (G : ℝ → ℝ) (hG : IntegrableOn G (Set.Ioi 0)) (hGn : ∀ t, 0 ≤ G t)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤ ENNReal.ofReal (G t)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ t in Set.Ioi 0, G t := by
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (∫ t in Set.Ioi 0, G t) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all μ hn) hf.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (G t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact htail t ht
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hGn)).symm
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  have hi : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all μ hn)).mp hfinite
  refine ⟨hi, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ hn)] at hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn),
    ENNReal.toReal_ofReal (integral_nonneg hGn)] using hh

end EllipticLaw.Section4
