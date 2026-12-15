module

public import EllipticLaw.Section4.DiniLogCutoff
public import EllipticLaw.Section4.DiniAtomless
public import EllipticLaw.Appendix.LogTransportCutoff

/-! # Logarithmic transport under the Dini hypothesis -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem dini_clipping_error_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℂ} (hF : Measurable F)
    (hD : HasDiniSmallBall (μ.map F)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (w : ℂ) :
    Integrable (fun x => |clippedLog δ (F x - w) - Real.log ‖F x - w‖|) μ ∧
      (∫ x, |clippedLog δ (F x - w) - Real.log ‖F x - w‖| ∂μ) ≤ diniEnvelope (μ.map F) δ := by
  have hh := logCutoffGap_integrable_dini_bound μ hF hD hδ hδ1 w
  have he : (fun x => logCutoffGap δ (F x - w)) =ᵐ[μ]
      (fun x => |clippedLog δ (F x - w) - Real.log ‖F x - w‖|) := by
    filter_upwards [dini_ae_ne_value μ hF hD w] with x hx
    exact (abs_clippedLog_sub_log_eq_gap hδ (sub_ne_zero.mpr hx)).symm
  exact ⟨hh.1.congr he, (integral_congr_ae he).symm.trans_le hh.2⟩

theorem dini_log_transport_cutoff_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℂ}
    (hF : Measurable F) (hG : Measurable G) (hLF : MemLp F 2 μ) (hLG : MemLp G 2 μ)
    (hDF : HasDiniSmallBall (μ.map F)) (hDG : HasDiniSmallBall (μ.map G))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖F x‖ - Real.log ‖G x‖|) μ ∧
      (∫ x, |Real.log ‖F x‖ - Real.log ‖G x‖| ∂μ) ≤
        diniEnvelope (μ.map F) δ + diniEnvelope (μ.map G) δ +
          Real.sqrt (∫ x, ‖F x - G x‖ ^ 2 ∂μ) / δ := by
  have hlogF := dini_log_norm_integrable μ hF hLF hDF
  have hlogG := dini_log_norm_integrable μ hG hLG hDG
  have heF := dini_clipping_error_integrable_bound μ hF hDF hδ hδ1 0
  have heG := dini_clipping_error_integrable_bound μ hG hDG hδ hδ1 0
  simp only [sub_zero] at heF heG
  have herr : Integrable (fun x => ‖F x - G x‖) μ := (hLF.sub hLG).integrable (by norm_num) |>.norm
  have hleft : Integrable (fun x => |Real.log ‖F x‖ - Real.log ‖G x‖|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using! (hlogF.sub hlogG).norm
  refine ⟨hleft, ?_⟩
  have hi := integral_mono hleft ((heF.1.add (herr.div_const δ)).add heG.1)
    (fun x => log_transport_pointwise_cutoff hδ (F x) (G x))
  rw [integral_add' (heF.1.add (herr.div_const δ)) heG.1,
    integral_add' heF.1 (herr.div_const δ), integral_div] at hi
  have hs := integral_norm_le_sqrt_secondMoment (hLF.sub hLG)
  have hdiv := div_le_div_of_nonneg_right hs hδ.le
  simp only [Pi.sub_apply] at hdiv
  linarith [heF.2, heG.2]

end EllipticLaw.Section4
