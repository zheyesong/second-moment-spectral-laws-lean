module

public import EllipticLaw.Appendix.FourierConcentration

/-! # Fourier smoothing with an additive characteristic-function plateau -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem interval_gaussian_plateau_char_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r c p : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-c * t ^ 2) + p)
    (s : ℝ) :
    ‖∫ t in Set.Icc (-r) r, charFun μ (s - t)‖ ≤ Real.sqrt (Real.pi / c) + 2 * r * p := by
  have hg : Integrable (fun t : ℝ => Real.exp (-c * (s - t) ^ 2)) :=
    (integrable_exp_neg_mul_sq hc).comp_sub_left s
  have hm : (volume.restrict (Set.Icc (-r) r)).real Set.univ = 2 * r := by
    simp [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul, hr.le]
  calc
    _ ≤ ∫ t in Set.Icc (-r) r, Real.exp (-c * (s - t) ^ 2) + p := by
      exact norm_integral_le_of_norm_le (hg.integrableOn.add (integrable_const p))
        (ae_of_all _ fun t => hchar (s - t))
    _ = (∫ t in Set.Icc (-r) r, Real.exp (-c * (s - t) ^ 2)) + 2 * r * p := by
      rw [integral_add hg.integrableOn (integrable_const p), integral_const, hm, smul_eq_mul]
    _ ≤ (∫ t : ℝ, Real.exp (-c * (s - t) ^ 2)) + 2 * r * p := by
      have hh := setIntegral_le_integral (s := Set.Icc (-r) r) hg (ae_of_all _ fun t => (Real.exp_pos _).le)
      linarith
    _ = _ := by
      rw [integral_sub_left_eq_self (fun t : ℝ => Real.exp (-c * t ^ 2)) volume s, integral_gaussian]

theorem double_interval_gaussian_plateau_char_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r c p : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-c * t ^ 2) + p) :
    ‖∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (-r) r, charFun μ (s - t)‖ ≤
      2 * r * (Real.sqrt (Real.pi / c) + 2 * r * p) := by
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Icc (-r) r))
    (C := Real.sqrt (Real.pi / c) + 2 * r * p)
    (f := fun s => ∫ t in Set.Icc (-r) r, charFun μ (s - t))
    (ae_of_all _ fun s => interval_gaussian_plateau_char_integral_bound μ hr hc hchar s)
  have hm : (volume.restrict (Set.Icc (-r) r)).real Set.univ = 2 * r := by
    simp [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul, hr.le]
  rw [hm] at hh
  nlinarith

theorem concentration_of_gaussian_plateau_char_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r c p : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-c * t ^ 2) + p) :
    μ.real {x | |x| ≤ r⁻¹} ≤ 2 / r * Real.sqrt (Real.pi / c) + 4 * p := by
  have hs := small_interval_probability_le_sinc_square μ hr
  have hd := double_interval_gaussian_plateau_char_bound μ hr hc hchar
  rw [double_interval_charFun_sinc_square μ hr, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hd
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  apply le_of_mul_le_mul_right (a := r ^ 2) (a0 := hr2)
  have he : (2 / r * Real.sqrt (Real.pi / c) + 4 * p) * r ^ 2 =
      2 * r * (Real.sqrt (Real.pi / c) + 2 * r * p) := by field_simp; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hs hr2.le]

theorem shifted_concentration_of_gaussian_plateau_char_bound (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {r c p : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-c * t ^ 2) + p) (a : ℝ) :
    μ.real {x | |x - a| ≤ r⁻¹} ≤ 2 / r * Real.sqrt (Real.pi / c) + 4 * p := by
  let ν := μ.map (fun x => x + (-a))
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hh := concentration_of_gaussian_plateau_char_bound ν hr hc (fun t => by
    dsimp only [ν]
    rw [charFun_map_add_const, norm_mul]
    simp only [real_inner_comm, RCLike.inner_apply, conj_trivial,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hchar t)
  rw [map_measureReal_apply (by fun_prop) (by measurability)] at hh
  simpa only [Set.preimage_ofPred_eq, sub_eq_add_neg] using hh

end EllipticLaw
