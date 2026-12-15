module

public import EllipticLaw.Appendix.LogSmallBallConsequences
public import EllipticLaw.Appendix.SmallBallNegativeMoments

/-! # Appendix A.4: exponential moments of normalized logarithms -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem nonnegative_rpow_le_one_add_square {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hq2 : q ≤ 2) : r ^ q ≤ 1 + r ^ 2 := by
  by_cases h1 : r ≤ 1
  · have hh : r ^ q ≤ 1 := Real.rpow_le_one hr h1 hq
    nlinarith [sq_nonneg r]
  · have hr1 : 1 ≤ r := le_of_not_ge h1
    have hh := Real.rpow_le_rpow_of_exponent_le hr1 hq2
    rw [Real.rpow_two] at hh
    linarith

theorem exp_abs_log_norm_le_powers {z : ℂ} (hz : z ≠ 0) (q : ℝ) :
    Real.exp (q * |Real.log ‖z‖|) ≤ ‖z‖ ^ q + ‖z‖ ^ (-q) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hn]
  rcases le_total 0 (Real.log ‖z‖) with hh | hh
  · rw [abs_of_nonneg hh, mul_comm q]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hh]
    have he : q * -Real.log ‖z‖ = Real.log ‖z‖ * -q := by ring
    rw [he]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

theorem HasPowerSmallBall.log_exponentialMoment_integrable_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℂ} {C a q : ℝ} (hSB : HasPowerSmallBall μ f C a)
    (hf : Measurable f) (hLp : MemLp f 2 μ) (hC : 0 ≤ C)
    (hq : 0 < q) (hqa : q < a) (hq2 : q ≤ 2) :
    Integrable (fun x => Real.exp (q * |Real.log ‖f x‖|)) μ ∧
      (∫ x, Real.exp (q * |Real.log ‖f x‖|) ∂μ) ≤
        2 + (∫ x, ‖f x‖ ^ 2 ∂μ) + C * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-a / q) := by
  have hsquare : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    exact hLp.integrable_norm_pow (by norm_num)
  have hm : Measurable (fun x => ‖f x‖ ^ q) := by fun_prop
  have hpositive : Integrable (fun x => ‖f x‖ ^ q) μ := by
    apply ((integrable_const (1 : ℝ)).add hsquare).mono_nonneg hm.aestronglyMeasurable
      (ae_of_all μ (fun x => Real.rpow_nonneg (norm_nonneg _) _))
    exact ae_of_all μ (fun x => nonnegative_rpow_le_one_add_square (norm_nonneg _) hq.le hq2)
  have hpbound : (∫ x, ‖f x‖ ^ q ∂μ) ≤ 1 + ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hh := integral_mono hpositive ((integrable_const (1 : ℝ)).add hsquare)
      (fun x => nonnegative_rpow_le_one_add_square (norm_nonneg _) hq.le hq2)
    rw [integral_add' (integrable_const (1 : ℝ)) hsquare] at hh
    simpa only [integral_const, probReal_univ, one_smul] using! hh
  have hnegative := hSB.negativeMoment_integrable_bound hf hC hq hqa
  have hle : ∀ᵐ x ∂μ, Real.exp (q * |Real.log ‖f x‖|) ≤ ‖f x‖ ^ q + ‖f x‖ ^ (-q) :=
    (hSB.ae_ne_zero (hq.trans hqa)).mono (fun x hx => exp_abs_log_norm_le_powers hx q)
  have hint : Integrable (fun x => Real.exp (q * |Real.log ‖f x‖|)) μ :=
    (hpositive.add hnegative.1).mono_nonneg
      ((measurable_const.mul hf.norm.log.abs).exp.aestronglyMeasurable)
      (ae_of_all μ (fun x => Real.exp_nonneg _)) hle
  refine ⟨hint, ?_⟩
  have hh := integral_mono_ae hint (hpositive.add hnegative.1) hle
  rw [integral_add' hpositive hnegative.1] at hh
  linarith [hnegative.2]

end EllipticLaw
