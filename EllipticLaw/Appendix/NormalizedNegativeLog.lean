module

public import EllipticLaw.Appendix.LogSmallBallConsequences
public import EllipticLaw.Appendix.LogTransportNormalization

/-! # Appendix A.4: negative logarithms on a variable coefficient scale -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem logCutoffGap_one_scale_le {z : ℂ} {M : ℝ} (hz : z ≠ 0) (hM : 0 < M) :
    logCutoffGap 1 z ≤ logCutoffGap 1 (z / (M : ℂ)) + max 0 (-Real.log M) := by
  unfold logCutoffGap
  rw [Real.log_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM,
    Real.log_div (norm_ne_zero_iff.mpr hz) hM.ne']
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · linarith [le_max_right 0 (0 - (Real.log ‖z‖ - Real.log M)), le_max_right 0 (-Real.log M)]

theorem normalized_smallBall_negativeLog_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Measurable f)
    {C a M : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 < M)
    (hSB : HasPowerSmallBall μ (fun x => f x / (M : ℂ)) C a) :
    Integrable (fun x => logCutoffGap 1 (f x)) μ ∧
      (∫ x, logCutoffGap 1 (f x) ∂μ) ≤ C / a + max 0 (-Real.log M) := by
  have hn := hSB.logCutoffGap_integrable_bound (hf.div_const _) hC ha zero_lt_one le_rfl
  have hle : ∀ᵐ x ∂μ, logCutoffGap 1 (f x) ≤
      logCutoffGap 1 (f x / (M : ℂ)) + max 0 (-Real.log M) := by
    filter_upwards [hSB.ae_ne_zero ha] with x hx
    have hz : f x ≠ 0 := by intro hh; simp [hh] at hx
    exact logCutoffGap_one_scale_le hz hM
  have hi : Integrable (fun x => logCutoffGap 1 (f x)) μ :=
    (hn.1.add (integrable_const _)).mono_nonneg
      ((logCutoffGap_measurable 1).comp hf).aestronglyMeasurable
      (ae_of_all μ (fun x => logCutoffGap_nonneg 1 (f x))) hle
  refine ⟨hi, ?_⟩
  have hh := integral_mono_ae hi (hn.1.add (integrable_const _)) hle
  rw [integral_add' hn.1 (integrable_const _)] at hh
  simp only [integral_const, probReal_univ, one_smul, Real.one_rpow, mul_one] at hh hn
  linarith [hn.2]

theorem normalized_smallBall_log_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Measurable f) (hLp : MemLp f 2 μ)
    {C a M : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 < M)
    (hSB : HasPowerSmallBall μ (fun x => f x / (M : ℂ)) C a) :
    Integrable (fun x => Real.log ‖f x‖) μ := by
  have hn := normalized_smallBall_negativeLog_bound μ hf hC ha hM hSB
  apply ((hLp.integrable (by norm_num)).norm.add hn.1).mono' hf.norm.log.aestronglyMeasurable
  apply ae_of_all
  intro x
  simpa only [Real.norm_eq_abs, Pi.add_apply] using! abs_log_norm_le_norm_add_gap (f x)

end EllipticLaw
