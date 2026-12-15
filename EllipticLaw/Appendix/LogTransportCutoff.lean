module

public import EllipticLaw.Appendix.LogSmallBallConsequences
public import EllipticLaw.Moments
public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.4: expected log transport from explicit power small balls and a coupling error -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_norm_le_sqrt_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hn := (hf.integrable (by norm_num)).norm
  have hs := integral_sq_le_integral_square hn (memLp_norm_square_integrable hf)
  have hq : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (∫ x, ‖f x‖ ^ 2 ∂μ)]

theorem log_transport_pointwise_cutoff {δ : ℝ} (hδ : 0 < δ) (z w : ℂ) :
    |Real.log ‖z‖ - Real.log ‖w‖| ≤
      |clippedLog δ z - Real.log ‖z‖| + ‖z - w‖ / δ +
        |clippedLog δ w - Real.log ‖w‖| := by
  have h1 := abs_sub_le (Real.log ‖z‖) (clippedLog δ z) (Real.log ‖w‖)
  have h2 := abs_sub_le (clippedLog δ z) (clippedLog δ w) (Real.log ‖w‖)
  have h3 := clippedLog_lipschitz hδ z w
  rw [abs_sub_comm (Real.log ‖z‖) (clippedLog δ z)] at h1
  linarith

/-- The A.4 cutoff inequality. The small-ball assertions remain explicit assumptions. -/
theorem log_transport_cutoff_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hSf : HasPowerSmallBall μ f C a) (hSg : HasPowerSmallBall μ g C a)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤
      2 * ((C * δ ^ a) / a) + Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) / δ := by
  have hlogf := hSf.log_norm_integrable hf hLf hC ha
  have hlogg := hSg.log_norm_integrable hg hLg hC ha
  have hef := hSf.clipping_error_integrable_bound hf hC ha hδ hδ1
  have heg := hSg.clipping_error_integrable_bound hg hC ha hδ hδ1
  have herr : Integrable (fun x => ‖f x - g x‖) μ := (hLf.sub hLg).integrable (by norm_num) |>.norm
  have hleft : Integrable (fun x => |Real.log ‖f x‖ - Real.log ‖g x‖|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using! (hlogf.sub hlogg).norm
  have hi := integral_mono hleft ((hef.1.add (herr.div_const δ)).add heg.1)
    (fun x => log_transport_pointwise_cutoff hδ (f x) (g x))
  rw [integral_add' (hef.1.add (herr.div_const δ)) heg.1,
    integral_add' hef.1 (herr.div_const δ), integral_div] at hi
  have hs := integral_norm_le_sqrt_secondMoment (hLf.sub hLg)
  have hdiv := div_le_div_of_nonneg_right hs hδ.le
  simp only [Pi.sub_apply] at hdiv
  linarith [hef.2, heg.2]

end EllipticLaw
