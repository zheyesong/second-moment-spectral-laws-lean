module

public import EllipticLaw.Appendix.DiskKernelNormalization
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # The normalized logarithmic disk kernel approximates continuous test functions -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def diskKernelSmoothTest (R : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℝ :=
  ∫ z : ℂ, f (w + z) * normalizedDiskLogKernel R z

theorem diskKernelSmoothTest_integrable {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ)
    (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (w : ℂ) :
    Integrable (fun z : ℂ => f (w + z) * normalizedDiskLogKernel R z) volume := by
  apply (normalizedDiskLogKernel_integrable hR).bdd_mul (c := M) (by fun_prop)
  exact ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using! hM (w + z))

theorem diskKernelSmoothTest_error_le {R δ ε : ℝ} (hR : 0 < R) (hRδ : R < δ)
    (f : ℂ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (hmod : ∀ x y : ℂ, dist x y < δ → |f x - f y| ≤ ε) (w : ℂ) :
    |diskKernelSmoothTest R f w - f w| ≤ ε := by
  have hK := normalizedDiskLogKernel_integrable hR
  have hp := diskKernelSmoothTest_integrable hR f hf hM w
  have hd : Integrable (fun z : ℂ => (f (w + z) - f w) * normalizedDiskLogKernel R z) volume := by
    apply hK.bdd_mul (c := 2 * M) (by fun_prop)
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    exact (abs_sub (f (w + z)) (f w)).trans (by linarith [hM (w + z), hM w])
  have hb (z : ℂ) : ‖(f (w + z) - f w) * normalizedDiskLogKernel R z‖ ≤
      ε * |normalizedDiskLogKernel R z| := by
    by_cases hz : ‖z‖ < R
    · rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply hmod
      simpa only [dist_eq_norm, add_sub_cancel_left] using! hz.trans hRδ
    · rw [normalizedDiskLogKernel_zero_of_norm_ge hR (le_of_not_gt hz)]
      simp
  have hh := (norm_integral_le_integral_norm
    (fun z : ℂ => (f (w + z) - f w) * normalizedDiskLogKernel R z)).trans
      (integral_mono hd.norm (hK.abs.const_mul ε) hb)
  rw [integral_const_mul, integral_abs_normalizedDiskLogKernel hR, mul_one] at hh
  have he : (∫ z : ℂ, (f (w + z) - f w) * normalizedDiskLogKernel R z) =
      diskKernelSmoothTest R f w - f w := by
    simp_rw [sub_mul]
    rw [integral_sub hp (hK.const_mul (f w)), integral_const_mul,
      integral_normalizedDiskLogKernel hR, mul_one]
    rfl
  rw [he, Real.norm_eq_abs] at hh
  exact hh

theorem diskKernelSmoothTest_uniform_approximation (f : ℂ → ℝ)
    (hf : UniformContinuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    ∀ ε > 0, ∃ δ > 0, ∀ R, 0 < R → R < δ → ∀ w,
      |diskKernelSmoothTest R f w - f w| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  refine ⟨δ, hδ, fun R hR hRδ w => diskKernelSmoothTest_error_le hR hRδ f hf.continuous hM ?_ w⟩
  intro x y hxy
  simpa only [Real.dist_eq] using! (hm hxy).le

end EllipticLaw
