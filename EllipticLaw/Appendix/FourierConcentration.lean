module

public import EllipticLaw.Appendix.FourierDoubleAverage
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! # Concentration from a bounded band of Gaussian characteristic-function bounds -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem small_interval_probability_le_sinc_square (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    μ.real {x | |x| ≤ r⁻¹} ≤ 4 * ∫ x, Real.sinc (r*x) ^ 2 ∂μ := by
  let E : Set ℝ := {x | |x| ≤ r⁻¹}
  have hE : MeasurableSet E := by dsimp [E]; measurability
  have hi := sinc_square_integrable μ r
  have hs : (1 / 4 : ℝ) * μ.real E ≤ ∫ x in E, Real.sinc (r*x) ^ 2 ∂μ := by
    apply setIntegral_ge_of_const_le_real hE (measure_ne_top _ _) _ hi.integrableOn
    intro x hx
    apply sinc_square_lower_of_abs_le_one
    rw [abs_mul, abs_of_pos hr]
    calc
      r * |x| ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hx hr.le
      _ = 1 := mul_inv_cancel₀ hr.ne'
  have hh := setIntegral_le_integral (s := E) hi (ae_of_all _ fun x => sq_nonneg _)
  change μ.real E ≤ _
  linarith

theorem interval_gaussian_char_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, |t| ≤ 2*r → ‖charFun μ t‖ ≤ Real.exp (-c*t^2))
    {s : ℝ} (hs : s ∈ Set.Icc (-r) r) :
    ‖∫ t in Set.Icc (-r) r, charFun μ (s-t)‖ ≤ Real.sqrt (Real.pi / c) := by
  have hg : Integrable (fun t : ℝ => Real.exp (-c*(s-t)^2)) := by
    exact (integrable_exp_neg_mul_sq hc).comp_sub_left s
  calc
    _ ≤ ∫ t in Set.Icc (-r) r, Real.exp (-c*(s-t)^2) := by
      apply norm_integral_le_of_norm_le hg.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      apply hchar
      exact abs_le.mpr ⟨by linarith [hs.1,hs.2,ht.1,ht.2], by linarith [hs.1,hs.2,ht.1,ht.2]⟩
    _ ≤ ∫ t : ℝ, Real.exp (-c*(s-t)^2) :=
      setIntegral_le_integral hg (ae_of_all _ fun t => (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi / c) := by
      rw [integral_sub_left_eq_self (fun t : ℝ => Real.exp (-c*t^2)) volume s,
        integral_gaussian]

theorem double_interval_gaussian_char_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, |t| ≤ 2*r → ‖charFun μ t‖ ≤ Real.exp (-c*t^2)) :
    ‖∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (-r) r, charFun μ (s-t)‖ ≤
      2*r*Real.sqrt (Real.pi/c) := by
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Icc (-r) r))
    (C := Real.sqrt (Real.pi/c)) (f := fun s => ∫ t in Set.Icc (-r) r, charFun μ (s-t))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact interval_gaussian_char_integral_bound μ hr hc hchar hs)
  have hm : (volume.restrict (Set.Icc (-r) r)).real Set.univ = 2*r := by
    simp [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul, hr.le]
  rw [hm] at hh
  nlinarith

theorem concentration_of_local_gaussian_char_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, |t| ≤ 2*r → ‖charFun μ t‖ ≤ Real.exp (-c*t^2)) :
    μ.real {x | |x| ≤ r⁻¹} ≤ 2/r * Real.sqrt (Real.pi/c) := by
  have hs := small_interval_probability_le_sinc_square μ hr
  have hd := double_interval_gaussian_char_bound μ hr hc hchar
  rw [double_interval_charFun_sinc_square μ hr, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hd
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  apply le_of_mul_le_mul_right (a := r^2) (a0 := hr2)
  calc
    μ.real {x | |x| ≤ r⁻¹} * r^2 ≤ (4 * ∫ x, Real.sinc (r*x)^2 ∂μ) * r^2 :=
      mul_le_mul_of_nonneg_right hs hr2.le
    _ ≤ 2*r*Real.sqrt (Real.pi/c) := by nlinarith
    _ = (2/r*Real.sqrt (Real.pi/c))*r^2 := by field_simp

end EllipticLaw
