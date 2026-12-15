module

public import EllipticLaw.Appendix.LogCutoffGap

/-! # Appendix A.4: logarithmic integrability and exact cutoff error from a power small-ball bound -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem clippedLog_sub_log_eq_gap {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    clippedLog δ z - Real.log ‖z‖ = logCutoffGap δ z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold clippedLog logCutoffGap
  by_cases h : ‖z‖ ≤ δ
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr (Real.log_le_log hn h))]
  · have h' : δ ≤ ‖z‖ := le_of_not_ge h
    rw [max_eq_left h', sub_self, max_eq_left (sub_nonpos.mpr (Real.log_le_log hδ h'))]

theorem abs_clippedLog_sub_log_eq_gap {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    |clippedLog δ z - Real.log ‖z‖| = logCutoffGap δ z := by
  rw [clippedLog_sub_log_eq_gap hδ hz, abs_of_nonneg (logCutoffGap_nonneg δ z)]

theorem abs_log_norm_le_norm_add_gap (z : ℂ) :
    |Real.log ‖z‖| ≤ ‖z‖ + logCutoffGap 1 z := by
  have hl := Real.log_le_self (norm_nonneg z)
  by_cases h : 0 ≤ Real.log ‖z‖
  · rw [abs_of_nonneg h]
    exact hl.trans (le_add_of_nonneg_right (logCutoffGap_nonneg 1 z))
  · have hn : 0 ≤ -Real.log ‖z‖ := neg_nonneg.mpr (le_of_not_ge h)
    rw [abs_of_nonpos (le_of_not_ge h)]
    simp only [logCutoffGap, Real.log_one, zero_sub, max_eq_right hn]
    exact le_add_of_nonneg_left (norm_nonneg z)

theorem HasPowerSmallBall.log_norm_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} {C a : ℝ}
    (h : HasPowerSmallBall μ f C a) (hf : Measurable f) (hLp : MemLp f 2 μ)
    (hC : 0 ≤ C) (ha : 0 < a) : Integrable (fun x => Real.log ‖f x‖) μ := by
  have hg := (h.logCutoffGap_integrable_bound hf hC ha (δ := 1) zero_lt_one le_rfl).1
  have hdom := (hLp.integrable (by norm_num)).norm.add hg
  apply hdom.mono' (hf.norm.log.aestronglyMeasurable)
  apply ae_of_all
  intro x
  simpa only [Real.norm_eq_abs, Pi.add_apply] using! abs_log_norm_le_norm_add_gap (f x)

theorem HasPowerSmallBall.clipping_error_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C a : ℝ} (h : HasPowerSmallBall μ f C a)
    (hf : Measurable f) (hC : 0 ≤ C) (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |clippedLog δ (f x) - Real.log ‖f x‖|) μ ∧
      (∫ x, |clippedLog δ (f x) - Real.log ‖f x‖| ∂μ) ≤ (C * δ ^ a) / a := by
  have hg := h.logCutoffGap_integrable_bound hf hC ha hδ hδ1
  have he : (fun x => logCutoffGap δ (f x)) =ᵐ[μ]
      (fun x => |clippedLog δ (f x) - Real.log ‖f x‖|) := by
    filter_upwards [h.ae_ne_zero ha] with x hx
    exact (abs_clippedLog_sub_log_eq_gap hδ hx).symm
  refine ⟨hg.1.congr he, ?_⟩
  rw [← integral_congr_ae he]
  exact hg.2

theorem HasPowerSmallBall.clippedLog_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} {C a : ℝ}
    (h : HasPowerSmallBall μ f C a) (hf : Measurable f) (hLp : MemLp f 2 μ)
    (hC : 0 ≤ C) (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => clippedLog δ (f x)) μ := by
  have hlog := h.log_norm_integrable hf hLp hC ha
  have hgap := (h.logCutoffGap_integrable_bound hf hC ha hδ hδ1).1
  apply (hlog.add hgap).congr
  filter_upwards [h.ae_ne_zero ha] with x hx
  have he := clippedLog_sub_log_eq_gap hδ hx
  dsimp only [Pi.add_apply]
  linarith

end EllipticLaw
