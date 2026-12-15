module

public import EllipticLaw.Appendix.PlanarLogKernel
public import EllipticLaw.Moments

/-! # A uniform square-integral bound for averaged negative logarithmic kernels

For every probability measure, Jensen and planar Fubini retain a bound that is
independent of that measure. This is a local-potential foundation, not the
remaining weak-convergence theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem planar_averaged_negative_log_square_bound (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    Integrable (fun z : ℂ => (∫ w, logCutoffGap 1 (z - w) ∂ν) ^ 2) volume ∧
      (∫ z : ℂ, (∫ w, logCutoffGap 1 (z - w) ∂ν) ^ 2) ≤ 2 * Real.pi := by
  let F : ℂ × ℂ → ℝ := fun p => logCutoffGap 1 (p.2 - p.1) ^ 2
  have hm : Measurable F :=
    ((logCutoffGap_measurable 1).comp (measurable_snd.sub measurable_fst)).pow_const 2
  have hf (w : ℂ) : Integrable (fun z => F (w, z)) volume ∧
      (∫ z, F (w, z)) ≤ 2 * Real.pi := planar_negative_log_square_integrable_bound_two_pi w
  have hOuter : Integrable (fun w => ∫ z, ‖F (w, z)‖) ν := by
    apply (integrable_const (2 * Real.pi)).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro w
    have hn : 0 ≤ ∫ z, F (w, z) := integral_nonneg (fun z => sq_nonneg _)
    simpa only [F, Real.norm_eq_abs, abs_pow, sq_abs, abs_of_nonneg hn] using! (hf w).2
  have hProd : Integrable F (ν.prod (volume : Measure ℂ)) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun w => (hf w).1), hOuter⟩
  have hAvg : Measurable (fun z : ℂ => ∫ w, logCutoffGap 1 (z - w) ∂ν) :=
    ((logCutoffGap_measurable 1).comp
      (measurable_snd.sub measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable
  have hJ : ∀ᵐ z ∂(volume : Measure ℂ), (∫ w, logCutoffGap 1 (z - w) ∂ν) ^ 2 ≤
      ∫ w, F (w, z) ∂ν := by
    filter_upwards [hProd.prod_left_ae] with z hz
    have hg : Measurable (fun w : ℂ => logCutoffGap 1 (z - w)) :=
      (logCutoffGap_measurable 1).comp (measurable_const.sub measurable_id)
    have hLp : MemLp (fun w : ℂ => logCutoffGap 1 (z - w)) 2 ν := by
      apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      simpa only [F, Real.norm_eq_abs, sq_abs] using! hz
    exact integral_sq_le_integral_square (hLp.integrable (by norm_num)) hz
  have hi : Integrable (fun z : ℂ => (∫ w, logCutoffGap 1 (z - w) ∂ν) ^ 2) volume :=
    hProd.integral_prod_right.mono_nonneg (hAvg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun z => sq_nonneg _)) hJ
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z, ∫ w, F (w, z) ∂ν := integral_mono_ae hi hProd.integral_prod_right hJ
    _ = ∫ w, (∫ z, F (w, z) ∂(volume : Measure ℂ)) ∂ν := (integral_integral_swap hProd).symm
    _ ≤ ∫ _ : ℂ, 2 * Real.pi ∂ν :=
      integral_mono hProd.integral_prod_left (integrable_const _) (fun w => (hf w).2)
    _ = _ := by simp

end EllipticLaw
