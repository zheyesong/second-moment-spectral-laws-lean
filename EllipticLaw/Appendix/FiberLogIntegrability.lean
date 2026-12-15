module

public import EllipticLaw.Appendix.NormalizedNegativeLog

/-! # Appendix A.4: the Fubini step in polynomial logarithmic integrability -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem fiber_smallBall_negativeLog_integrable {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ξ → ℂ} (hF : Measurable F) {M : Ω → ℝ}
    (hMlog : Integrable (fun x => max 0 (-Real.log (M x))) μ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hSB : ∀ᵐ x ∂μ, 0 < M x ∧
      HasPowerSmallBall ν (fun y => F (x, y) / (M x : ℂ)) C a) :
    Integrable (fun p => logCutoffGap 1 (F p)) (μ.prod ν) ∧
      (∫ p, logCutoffGap 1 (F p) ∂μ.prod ν) ≤
        C / a + ∫ x, max 0 (-Real.log (M x)) ∂μ := by
  let G : Ω × Ξ → ℝ := fun p => logCutoffGap 1 (F p)
  have hGm : Measurable G := (logCutoffGap_measurable 1).comp hF
  have hsections : ∀ᵐ x ∂μ, Integrable (fun y => G (x, y)) ν ∧
      (∫ y, G (x, y) ∂ν) ≤ C / a + max 0 (-Real.log (M x)) := by
    filter_upwards [hSB] with x hx
    exact normalized_smallBall_negativeLog_bound ν (hF.comp measurable_prodMk_left) hC ha hx.1 hx.2
  have hnorm (x : Ω) : (∫ y, ‖G (x, y)‖ ∂ν) = ∫ y, G (x, y) ∂ν := by
    congr 1
    funext y
    exact Real.norm_of_nonneg (logCutoffGap_nonneg 1 _)
  have hinner : Integrable (fun x => ∫ y, ‖G (x, y)‖ ∂ν) μ := by
    apply ((integrable_const (C / a)).add hMlog).mono_nonneg
      (hGm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · exact ae_of_all μ (fun x => integral_nonneg (fun y => norm_nonneg _))
    · filter_upwards [hsections] with x hx
      rw [hnorm]
      exact hx.2
  have hi : Integrable G (μ.prod ν) :=
    (integrable_prod_iff hGm.aestronglyMeasurable).mpr ⟨hsections.mono (fun _ hx => hx.1), hinner⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod G hi]
  have hb := integral_mono_ae hi.integral_prod_left ((integrable_const (C / a)).add hMlog)
    (hsections.mono (fun _ hx => hx.2))
  rw [integral_add' (integrable_const (C / a)) hMlog] at hb
  simpa only [integral_const, probReal_univ, one_smul] using! hb

theorem fiber_smallBall_log_norm_integrable {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ξ → ℂ} (hF : Measurable F) (hLp : MemLp F 2 (μ.prod ν)) {M : Ω → ℝ}
    (hMlog : Integrable (fun x => max 0 (-Real.log (M x))) μ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hSB : ∀ᵐ x ∂μ, 0 < M x ∧
      HasPowerSmallBall ν (fun y => F (x, y) / (M x : ℂ)) C a) :
    Integrable (fun p => Real.log ‖F p‖) (μ.prod ν) := by
  have hn := fiber_smallBall_negativeLog_integrable μ ν hF hMlog hC ha hSB
  apply ((hLp.integrable (by norm_num)).norm.add hn.1).mono' hF.norm.log.aestronglyMeasurable
  exact ae_of_all (μ.prod ν) (fun p => by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using! abs_log_norm_le_norm_add_gap (F p))

end EllipticLaw
