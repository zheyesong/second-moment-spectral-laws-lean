module

public import EllipticLaw.Appendix.PowerSmallBall

/-! # Appendix A.4: small balls give exponential tails for logarithmic cutoff gaps -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def logCutoffGap (δ : ℝ) (z : ℂ) : ℝ := max 0 (Real.log δ - Real.log ‖z‖)

theorem logCutoffGap_nonneg (δ : ℝ) (z : ℂ) : 0 ≤ logCutoffGap δ z := le_max_left _ _

theorem logCutoffGap_measurable (δ : ℝ) : Measurable (logCutoffGap δ) := by
  unfold logCutoffGap
  fun_prop

theorem logCutoffGap_tail_subset {Ω : Type*} (f : Ω → ℂ) {δ t : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t) :
    {x | t < logCutoffGap δ (f x)} ⊆ {x | ‖f x‖ ≤ δ * Real.exp (-t)} := by
  intro x hx
  have hd : t < Real.log δ - Real.log ‖f x‖ := by
    exact (lt_max_iff.mp hx).resolve_left (not_lt_of_ge ht.le)
  have hn : 0 < ‖f x‖ := by
    by_contra h
    have hz : ‖f x‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    rw [hz, Real.log_zero, sub_zero] at hd
    exact (not_lt_of_ge (Real.log_nonpos hδ.le hδ1)) (ht.trans hd)
  have he := Real.exp_lt_exp.mpr (show Real.log ‖f x‖ < Real.log δ - t by linarith)
  rw [Real.exp_log hn, Real.exp_sub, Real.exp_log hδ] at he
  simpa only [Set.mem_ofPred_eq, Real.exp_neg, div_eq_mul_inv] using! he.le

theorem HasPowerSmallBall.logCutoffGap_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C a : ℝ} (h : HasPowerSmallBall μ f C a)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) (ht : 0 < t) :
    μ {x | t < logCutoffGap δ (f x)} ≤ ENNReal.ofReal ((C * δ ^ a) * Real.exp (-a * t)) := by
  have hscale : δ * Real.exp (-t) < 1 := by
    have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ((mul_le_mul_of_nonneg_right hδ1 (Real.exp_pos _).le).trans_eq (one_mul _)).trans_lt he
  calc
    _ ≤ μ {x | ‖f x‖ ≤ δ * Real.exp (-t)} := measure_mono (logCutoffGap_tail_subset f hδ hδ1 ht)
    _ ≤ ENNReal.ofReal (C * (δ * Real.exp (-t)) ^ a) := h _ (mul_pos hδ (Real.exp_pos _)) hscale
    _ = _ := by
      rw [Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul]
      have he : -t * a = -a * t := by ring
      rw [he]
      congr 1
      ring

theorem HasPowerSmallBall.logCutoffGap_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C a : ℝ} (h : HasPowerSmallBall μ f C a)
    (hf : Measurable f) (hC : 0 ≤ C) (ha : 0 < a)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => logCutoffGap δ (f x)) μ ∧
      (∫ x, logCutoffGap δ (f x) ∂μ) ≤ (C * δ ^ a) / a := by
  exact exponential_tail_integrable_bound μ ((logCutoffGap_measurable δ).comp hf)
    (fun x => logCutoffGap_nonneg δ (f x)) (mul_nonneg hC (Real.rpow_nonneg hδ.le _)) ha
    (h.logCutoffGap_tail hδ hδ1)

end EllipticLaw
