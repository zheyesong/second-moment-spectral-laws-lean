module

public import EllipticLaw.Appendix.LogExponentialMoments
public import EllipticLaw.Appendix.LogTransportNormalization

/-! # Appendix A.4: resampling exponential moments on one common coefficient scale -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exp_abs_sub_le_half_exp_double_abs {q : ℝ} (hq : 0 ≤ q) (u v : ℝ) :
    Real.exp (q * |u - v|) ≤
      (Real.exp (2 * q * |u|) + Real.exp (2 * q * |v|)) / 2 := by
  have h1 : Real.exp (q * |u|) ^ 2 = Real.exp (2 * q * |u|) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (q * |v|) ^ 2 = Real.exp (2 * q * |v|) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (q * |u| + q * |v|) := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_left (abs_sub u v) hq
      nlinarith)
    _ = Real.exp (q * |u|) * Real.exp (q * |v|) := Real.exp_add _ _
    _ ≤ _ := by nlinarith [sq_nonneg (Real.exp (q * |u|) - Real.exp (q * |v|))]

theorem log_resampling_exponentialMoment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℂ} {C a q K : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    (hC : 0 ≤ C) (hq : 0 < q) (hqa : 2 * q < a) (hq1 : q ≤ 1)
    (hSf : HasPowerSmallBall μ f C a) (hSg : HasPowerSmallBall μ g C a)
    (hMf : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ K) (hMg : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ K) :
    Integrable (fun x => Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|)) μ ∧
      (∫ x, Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|) ∂μ) ≤
        2 + K + C * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-a / (2 * q)) := by
  have hq' : 0 < 2 * q := by linarith
  have hq2 : 2 * q ≤ 2 := by linarith
  have h1 := hSf.log_exponentialMoment_integrable_bound hf hLf hC hq' hqa hq2
  have h2 := hSg.log_exponentialMoment_integrable_bound hg hLg hC hq' hqa hq2
  have hright : Integrable (fun x =>
      (Real.exp (2 * q * |Real.log ‖f x‖|) + Real.exp (2 * q * |Real.log ‖g x‖|)) / 2) μ :=
    (h1.1.add h2.1).div_const 2
  have hle : ∀ x, Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|) ≤
      (Real.exp (2 * q * |Real.log ‖f x‖|) + Real.exp (2 * q * |Real.log ‖g x‖|)) / 2 :=
    fun x => exp_abs_sub_le_half_exp_double_abs hq.le _ _
  have hint : Integrable (fun x => Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|)) μ :=
    hright.mono_nonneg
      ((measurable_const.mul ((hf.norm.log.sub hg.norm.log).abs)).exp.aestronglyMeasurable)
      (ae_of_all μ (fun x => Real.exp_nonneg _)) (ae_of_all μ hle)
  refine ⟨hint, ?_⟩
  have hh := integral_mono hint hright hle
  rw [integral_div, integral_add h1.1 h2.1] at hh
  linarith [h1.2, h2.2]

theorem normalized_log_resampling_exponentialMoment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℂ} {C a q K M : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hLf : MemLp f 2 μ) (hLg : MemLp g 2 μ)
    (hC : 0 ≤ C) (hq : 0 < q) (hqa : 2 * q < a) (hq1 : q ≤ 1) (hM : 0 < M)
    (hSf : HasPowerSmallBall μ (fun x => f x / (M : ℂ)) C a)
    (hSg : HasPowerSmallBall μ (fun x => g x / (M : ℂ)) C a)
    (hMf : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ K * M ^ 2)
    (hMg : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ K * M ^ 2) :
    Integrable (fun x => Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|)) μ ∧
      (∫ x, Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|) ∂μ) ≤
        2 + K + C * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-a / (2 * q)) := by
  have hnorm (h : Ω → ℂ) :
      (∫ x, ‖h x / (M : ℂ)‖ ^ 2 ∂μ) = (∫ x, ‖h x‖ ^ 2 ∂μ) / M ^ 2 := by
    simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, div_pow]
    exact integral_div _ _
  have h1 : (∫ x, ‖f x / (M : ℂ)‖ ^ 2 ∂μ) ≤ K := by
    rw [hnorm]
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr hMf
  have h2 : (∫ x, ‖g x / (M : ℂ)‖ ^ 2 ∂μ) ≤ K := by
    rw [hnorm]
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr hMg
  have hh := log_resampling_exponentialMoment_bound μ (hf.div_const _) (hg.div_const _)
    (memLp_div_real_const hLf M) (memLp_div_real_const hLg M) hC hq hqa hq1 hSf hSg h1 h2
  have he : (fun x => Real.exp (q * |Real.log ‖f x / (M : ℂ)‖ - Real.log ‖g x / (M : ℂ)‖|)) =ᵐ[μ]
      (fun x => Real.exp (q * |Real.log ‖f x‖ - Real.log ‖g x‖|)) := by
    filter_upwards [hSf.ae_ne_zero (by linarith), hSg.ae_ne_zero (by linarith)] with x hx hy
    have hfx : f x ≠ 0 := by intro hz; simp [hz] at hx
    have hgx : g x ≠ 0 := by intro hz; simp [hz] at hy
    simp only [log_norm_difference_div_real_const hM hfx hgx]
  exact ⟨hh.1.congr he, (integral_congr_ae he).symm.trans_le hh.2⟩

end EllipticLaw
