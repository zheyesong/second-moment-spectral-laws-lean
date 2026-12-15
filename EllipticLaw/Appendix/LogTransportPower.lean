module

public import EllipticLaw.Appendix.LogTransportCutoff

/-! # Appendix A.4: optimize the cutoff and obtain the logarithmic transport exponent -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem transport_power_cutoff_identities {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    d / d ^ (1 / (a + 1)) = d ^ (a / (a + 1)) ∧
      (d ^ (1 / (a + 1))) ^ a = d ^ (a / (a + 1)) := by
  have hden : a + 1 ≠ 0 := by linarith
  constructor
  · conv_lhs => lhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_sub hd]
    congr 1
    field_simp
    ring
  · rw [← Real.rpow_mul hd.le]
    congr 1
    ring

theorem log_transport_power_bound_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C a L d : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hL : 0 ≤ L) (hd : 0 < d) (hd1 : d ≤ 1)
    (hSf : HasPowerSmallBall μ f C a) (hSg : HasPowerSmallBall μ g C a)
    (herror : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤ (L + 2 * C / a) * d ^ (a / (a + 1)) := by
  let δ := d ^ (1 / (a + 1))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hd _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hd.le hd1 (by positivity)
  have hq : 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hroot : Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L * d := by
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (∫ x, ‖f x - g x‖ ^ 2 ∂μ), mul_nonneg hL hd.le]
  have hid := transport_power_cutoff_identities hd ha
  calc
    _ ≤ 2 * ((C * δ ^ a) / a) + Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) / δ :=
      log_transport_cutoff_bound hf hg hLf hLg hC ha hSf hSg hδ hδ1
    _ ≤ 2 * ((C * δ ^ a) / a) + (L * d) / δ :=
      by
        have hh := div_le_div_of_nonneg_right hroot hδ.le
        linarith
    _ = 2 * C / a * δ ^ a + L * (d / δ) := by ring
    _ = _ := by
      dsimp only [δ]
      rw [hid.1, hid.2]
      ring

/-- This is the `1/49` exponent of (3.11), conditional on the A.3 power `1/48`. -/
theorem log_transport_one_forty_nine_bound_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    {C L d : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 < d) (hd1 : d ≤ 1)
    (hSf : HasPowerSmallBall μ f C (1 / 48)) (hSg : HasPowerSmallBall μ g C (1 / 48))
    (herror : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ L ^ 2 * d ^ 2) :
    (∫ x, |Real.log ‖f x‖ - Real.log ‖g x‖| ∂μ) ≤ (L + 96 * C) * d ^ (1 / 49 : ℝ) := by
  have h := log_transport_power_bound_pos hf hg hLf hLg hC (by norm_num : (0 : ℝ) < 1 / 48)
    hL hd hd1 hSf hSg herror
  norm_num at h ⊢
  have hc : L + 2 * C / (1 / 48 : ℝ) = L + 96 * C := by ring
  rw [hc] at h
  exact h

end EllipticLaw
