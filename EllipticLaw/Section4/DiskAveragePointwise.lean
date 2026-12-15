module

public import EllipticLaw.Section4.PotentialRecoveryFromAEEq

/-! # Disk averaging recovers a potential at every continuity point -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem diskAverage_tendsto_at_continuity (p : ℂ → ℝ) (hp : Measurable p) (z : ℂ)
    (hc : ContinuousAt p z) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (h0 : Tendsto R atTop (nhds 0)) :
    Tendsto (fun n => diskAverage (R n) p z) atTop (nhds (p z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  have he : ∀ᶠ n in atTop, R n < δ := h0.eventually (gt_mem_nhds hδ)
  filter_upwards [he] with n hn
  let μ := diskProbabilityMeasure (R n)
  letI : IsProbabilityMeasure μ := diskProbabilityMeasure_probability (hR n)
  have hb : ∀ᵐ v ∂μ, ‖p (z + v) - p z‖ ≤ ε / 2 := by
    filter_upwards [ae_diskProbabilityMeasure_mem_ball (R n)] with v hv
    have hv' : ‖v‖ < R n := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    exact (hd (by simpa only [dist_eq_norm, add_sub_cancel_left] using hv'.trans hn)).le
  have hi : Integrable (fun v => p (z + v) - p z) μ :=
    Integrable.of_mem_Icc (-(ε / 2)) (ε / 2)
      ((hp.comp (measurable_const.add measurable_id)).sub measurable_const).aemeasurable
      (by filter_upwards [hb] with v hv; exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hv))
  have hip : Integrable (fun v => p (z + v)) μ := by
    have hh := hi.add (integrable_const (p z))
    change Integrable (fun v => p (z + v) - p z + p z) μ at hh
    simpa only [sub_add_cancel] using hh
  have hb' := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hip (integrable_const (p z)), integral_const, probReal_univ, one_smul] at hb'
  rw [diskAverage_eq_integral_diskProbabilityMeasure (hR n)]
  change ‖(∫ v, p (z + v) ∂μ) - p z‖ < ε
  rw [mul_one] at hb'
  exact hb'.trans_lt (by linarith)

theorem integrable_of_ae_limit_and_integral_norm_limit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → ℝ) (F : α → ℝ)
    (hi : ∀ n, Integrable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (F x)))
    (L : ℝ) (hL : Tendsto (fun n => ∫ x, ‖f n x‖ ∂μ) atTop (nhds L)) :
    Integrable F μ := by
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable) hlim
  have he : (∫⁻ x, ‖F x‖ₑ ∂μ) ≤ liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun n => ‖f n x‖ₑ) atTop ∂μ :=
        lintegral_congr_ae (by filter_upwards [hlim] with x hx; exact hx.enorm.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.aemeasurable.enorm)
  have hle : liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop = ENNReal.ofReal L := by
    have h := ENNReal.continuous_ofReal.tendsto L |>.comp hL
    change Tendsto (fun n => ENNReal.ofReal (∫ x, ‖f n x‖ ∂μ)) atTop (nhds (ENNReal.ofReal L)) at h
    simp_rw [ofReal_integral_norm_eq_lintegral_enorm (hi _)] at h
    exact h.liminf_eq
  exact ⟨hm, he.trans_lt (hle ▸ ENNReal.ofReal_lt_top)⟩

end EllipticLaw.Section4
