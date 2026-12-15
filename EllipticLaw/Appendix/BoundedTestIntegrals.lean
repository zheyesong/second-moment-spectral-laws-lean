module

public import EllipticLaw.Appendix.DiskKernelTestDuality

/-! # Probability integrals of bounded tests and their uniform approximation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bounded_real_function_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) : Integrable f μ := by
  have hh : MemLp f 1 μ := MemLp.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using! hM x))
  exact hh.integrable le_rfl

theorem probability_integral_abs_error_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {δ : ℝ} (hδ : ∀ x, |f x - g x| ≤ δ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ δ := by
  have hn := norm_integral_le_integral_norm (fun x => f x - g x) (μ := μ)
  rw [integral_sub hf hg] at hn
  have hb := integral_mono (hf.sub hg).norm (integrable_const δ)
    (fun x => by simpa only [Real.norm_eq_abs] using! hδ x)
  simp only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at hn hb
  exact hn.trans hb

theorem diskKernelSmoothTest_integrable_measure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 < R) (φ : ℂ → ℝ) (hφ : Continuous φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    Integrable (diskKernelSmoothTest R φ) μ := by
  have hh := (diskKernel_test_product_integrable μ hR φ hφ hM).integral_prod_left
  simp_rw [diskKernel_test_translated_integral hR] at hh
  exact hh

end EllipticLaw
