module

public import EllipticLaw.Appendix.LogTransportRate

/-! # Appendix A.4: a shared positive coefficient scale cancels from logarithmic transport -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem memLp_div_real_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 μ) (M : ℝ) : MemLp (fun x => f x / (M : ℂ)) 2 μ := by
  simpa only [div_eq_mul_inv, mul_comm] using! hf.const_mul ((M : ℂ)⁻¹)

theorem meanSquare_div_real_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℂ) {M : ℝ} (hM : 0 < M) :
    (∫ x, ‖f x / (M : ℂ) - g x / (M : ℂ)‖ ^ 2 ∂μ) =
      (∫ x, ‖f x - g x‖ ^ 2 ∂μ) / M ^ 2 := by
  have he (x : Ω) : ‖f x / (M : ℂ) - g x / (M : ℂ)‖ ^ 2 = ‖f x - g x‖ ^ 2 / M ^ 2 := by
    rw [← sub_div, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  simp_rw [he]
  exact integral_div _ _

theorem log_norm_difference_div_real_const {z w : ℂ} {M : ℝ}
    (hM : 0 < M) (hz : z ≠ 0) (hw : w ≠ 0) :
    Real.log ‖z / (M : ℂ)‖ - Real.log ‖w / (M : ℂ)‖ = Real.log ‖z‖ - Real.log ‖w‖ := by
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM,
    Real.log_div (norm_ne_zero_iff.mpr hz) hM.ne', Real.log_div (norm_ne_zero_iff.mpr hw) hM.ne']
  ring

/-- Normalize by the shared coefficient scale, apply the cutoff proof, and cancel that scale. -/
theorem normalized_log_transport_power_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C a L d M : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hM : 0 < M)
    (hSf : HasPowerSmallBall μ (fun x => f x / (M : ℂ)) C a)
    (hSg : HasPowerSmallBall μ (fun x => g x / (M : ℂ)) C a)
    (herror : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2 * M ^ 2) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤ (L + 2 * C / a) * d ^ (a / (a + 1)) := by
  have he : (∫ x, ‖f x / (M : ℂ) - g x / (M : ℂ)‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2 := by
    rw [meanSquare_div_real_const μ f g hM]
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr herror
  have h := log_transport_power_bound (hf.div_const _) (hg.div_const _)
    (memLp_div_real_const hLf M) (memLp_div_real_const hLg M) hC ha hL hd hd1 hSf hSg he
  have hi : (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) =
      ∫ x, |Real.log ‖f x / (M : ℂ)‖ - Real.log ‖g x / (M : ℂ)‖| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hSf.ae_ne_zero ha, hSg.ae_ne_zero ha] with x hx hy
    have hfx : f x ≠ 0 := by intro hz; simp [hz] at hx
    have hgx : g x ≠ 0 := by intro hz; simp [hz] at hy
    rw [log_norm_difference_div_real_const hM hfx hgx]
  rw [hi]
  exact h

theorem normalized_log_transport_one_forty_nine_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C L d M : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hM : 0 < M)
    (hSf : HasPowerSmallBall μ (fun x => f x / (M : ℂ)) C (1 / 48))
    (hSg : HasPowerSmallBall μ (fun x => g x / (M : ℂ)) C (1 / 48))
    (herror : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2 * M ^ 2) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤ (L + 96 * C) * d ^ (1 / 49 : ℝ) := by
  have h := normalized_log_transport_power_bound hf hg hLf hLg hC (by norm_num : (0 : ℝ) < 1 / 48)
    hL hd hd1 hM hSf hSg herror
  norm_num at h ⊢
  have hc : L + 2 * C / (1 / 48 : ℝ) = L + 96 * C := by ring
  rw [hc] at h
  exact h

end EllipticLaw
