module

public import EllipticLaw.Appendix.LogTransportPower

/-! # Appendix A.4: include zero coupling error in the logarithmic transport bound -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem meanSquare_zero_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hz : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) = 0) : f =ᵐ[μ] g := by
  have hi : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := memLp_norm_square_integrable (hf.sub hg)
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x - g x‖) hi).mp hz
  filter_upwards [he] with x hx
  have hn : ‖f x - g x‖ = 0 := by
    dsimp only [Pi.zero_apply] at hx
    nlinarith [norm_nonneg (f x - g x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem log_transport_power_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C a L d : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hL : 0 ≤ L) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hSf : HasPowerSmallBall μ f C a) (hSg : HasPowerSmallBall μ g C a)
    (herror : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤ (L + 2 * C / a) * d ^ (a / (a + 1)) := by
  by_cases hz : d = 0
  · have hi : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) = 0 := by
      rw [hz] at herror
      have hn : 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
      have hle : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 0 := by
        simpa only [zero_pow two_ne_zero, mul_zero] using herror
      exact le_antisymm hle hn
    have hae := meanSquare_zero_ae_eq hLf hLg hi
    have hlog : (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) = 0 := by
      calc
        _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hae] with x hx
          simp [hx]
        _ = 0 := integral_zero _ _
    rw [hlog, hz, Real.zero_rpow (div_pos ha (by linarith)).ne', mul_zero]
  · exact log_transport_power_bound_pos hf hg hLf hLg hC ha hL (lt_of_le_of_ne hd (Ne.symm hz))
      hd1 hSf hSg herror

theorem log_transport_one_forty_nine_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C L d : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hSf : HasPowerSmallBall μ f C (1 / 48)) (hSg : HasPowerSmallBall μ g C (1 / 48))
    (herror : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤ (L + 96 * C) * d ^ (1 / 49 : ℝ) := by
  have h := log_transport_power_bound hf hg hLf hLg hC (by norm_num : (0 : ℝ) < 1 / 48)
    hL hd hd1 hSf hSg herror
  norm_num at h ⊢
  have hc : L + 2 * C / (1 / 48 : ℝ) = L + 96 * C := by ring
  rw [hc] at h
  exact h

end EllipticLaw
