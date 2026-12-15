module

public import EllipticLaw.Appendix.ExponentialTailIntegral

/-! # Layer-cake integration against an arbitrary integrable tail bound -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_tail_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) (hgn : ∀ t, 0 < t → 0 ≤ g t)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤ ENNReal.ofReal (g t)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ t in Set.Ioi 0, g t := by
  have hg0 : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact hgn t ht
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (∫ t in Set.Ioi 0, g t) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all μ hn) hf.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact htail t ht
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hg hg0).symm
  have hint : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all μ hn)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  refine ⟨hint, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ hn)] at hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0)] using hh

end EllipticLaw
