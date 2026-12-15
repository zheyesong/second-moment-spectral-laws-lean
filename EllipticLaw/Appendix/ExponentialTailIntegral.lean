module

public import EllipticLaw.Appendix.Transport

/-! # Appendix A.4: exponential tails imply integrability and a quantitative expectation bound -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- A layer-cake estimate with all measure and measurability hypotheses explicit. -/
theorem exponential_tail_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤ ENNReal.ofReal (C * Real.exp (-a * t))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C / a := by
  have hneg : -a < 0 := neg_neg_of_pos ha
  have hexp : Integrable (fun t : ℝ => C * Real.exp (-a * t)) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul C
  have hnonneg : ∀ t : ℝ, 0 ≤ C * Real.exp (-a * t) := fun t => mul_nonneg hC (Real.exp_pos _).le
  have hvalue : (∫ t : ℝ in Set.Ioi 0, C * Real.exp (-a * t)) = C / a := by
    rw [integral_const_mul, integral_exp_mul_Ioi hneg 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (C / a) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all μ hn) hf.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (C * Real.exp (-a * t)) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with t ht
        exact htail t ht
      _ = ENNReal.ofReal (C / a) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ hnonneg), hvalue]
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  have hint : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all μ hn)).mp hfinite
  refine ⟨hint, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ hn)] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn), ENNReal.toReal_ofReal (div_nonneg hC ha.le)] using h

end EllipticLaw
