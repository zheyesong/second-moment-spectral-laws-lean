module

public import EllipticLaw.Appendix.DiskKernelApproximation
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # Fubini duality for test functions and the logarithmic smoothing kernel -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem normalizedDiskLogKernel_norm_congr (R : ℝ) {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    normalizedDiskLogKernel R z = normalizedDiskLogKernel R w := by
  unfold normalizedDiskLogKernel diskLogSmoothingKernel
  rw [h]

theorem normalizedDiskLogKernel_sub_comm (R : ℝ) (z w : ℂ) :
    normalizedDiskLogKernel R (z - w) = normalizedDiskLogKernel R (w - z) :=
  normalizedDiskLogKernel_norm_congr R (norm_sub_rev _ _)

theorem translated_normalizedDiskLogKernel_integrable {R : ℝ} (hR : 0 < R) (w : ℂ) :
    Integrable (fun z : ℂ => normalizedDiskLogKernel R (w - z)) volume := by
  have hh := (normalizedDiskLogKernel_integrable hR).comp_sub_right w
  apply hh.congr
  exact ae_of_all _ (fun z => normalizedDiskLogKernel_sub_comm R z w)

theorem integral_abs_translated_normalizedDiskLogKernel {R : ℝ} (hR : 0 < R) (w : ℂ) :
    (∫ z : ℂ, |normalizedDiskLogKernel R (w - z)|) = 1 := by
  calc
    _ = ∫ z : ℂ, |normalizedDiskLogKernel R (z - w)| := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => congrArg abs (normalizedDiskLogKernel_sub_comm R w z))
    _ = ∫ z : ℂ, |normalizedDiskLogKernel R z| := by
      simpa only [Function.comp_def] using! integral_sub_right_eq_self (μ := (volume : Measure ℂ))
        (fun z : ℂ => |normalizedDiskLogKernel R z|) w
    _ = _ := integral_abs_normalizedDiskLogKernel hR

theorem diskKernel_test_translated_integral {R : ℝ} (_hR : 0 < R) (f : ℂ → ℝ) (w : ℂ) :
    (∫ z : ℂ, f z * normalizedDiskLogKernel R (w - z)) = diskKernelSmoothTest R f w := by
  calc
    _ = ∫ z : ℂ, f z * normalizedDiskLogKernel R (z - w) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => congrArg (fun a : ℝ => f z * a) (normalizedDiskLogKernel_sub_comm R w z))
    _ = ∫ z : ℂ, f (w + z) * normalizedDiskLogKernel R z := by
      have hh := integral_add_left_eq_self (μ := (volume : Measure ℂ))
        (fun z : ℂ => f z * normalizedDiskLogKernel R (z - w)) w
      simpa only [add_sub_cancel_left] using! hh.symm
    _ = _ := rfl

theorem diskKernel_test_product_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    Integrable (fun p : ℂ × ℂ => f p.2 * normalizedDiskLogKernel R (p.1 - p.2)) (μ.prod volume) := by
  have hF : Measurable (fun p : ℂ × ℂ => f p.2 * normalizedDiskLogKernel R (p.1 - p.2)) := by fun_prop
  have hfib (w : ℂ) : Integrable (fun z : ℂ => |f z * normalizedDiskLogKernel R (w - z)|) volume ∧
      (∫ z : ℂ, |f z * normalizedDiskLogKernel R (w - z)|) ≤ M := by
    have hi := (translated_normalizedDiskLogKernel_integrable hR w).bdd_mul hf.measurable.aestronglyMeasurable
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using! hM z))
    refine ⟨hi.abs, ?_⟩
    have hb : ∀ z : ℂ, |f z * normalizedDiskLogKernel R (w - z)| ≤ M * |normalizedDiskLogKernel R (w - z)| := by
      intro z
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
    have hh := integral_mono hi.abs ((translated_normalizedDiskLogKernel_integrable hR w).abs.const_mul M) hb
    rw [integral_const_mul, integral_abs_translated_normalizedDiskLogKernel hR w, mul_one] at hh
    exact hh
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound μ (volume : Measure ℂ) hF.abs
    (fun _ => abs_nonneg _) (fun _ => M) (integrable_const _) (ae_of_all _ hfib)
  exact (integrable_norm_iff hF.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using! hh.1)

theorem diskKernel_test_duality (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    (∫ z : ℂ, f z * (∫ w, normalizedDiskLogKernel R (w - z) ∂μ)) =
      ∫ w, diskKernelSmoothTest R f w ∂μ := by
  have hi := diskKernel_test_product_integrable μ hR f hf hM
  calc
    _ = ∫ z : ℂ, ∫ w, f z * normalizedDiskLogKernel R (w - z) ∂μ := by simp_rw [integral_const_mul]
    _ = ∫ w, (∫ z : ℂ, f z * normalizedDiskLogKernel R (w - z)) ∂μ :=
      (integral_integral_swap hi).symm
    _ = _ := by simp_rw [diskKernel_test_translated_integral hR]

end EllipticLaw
