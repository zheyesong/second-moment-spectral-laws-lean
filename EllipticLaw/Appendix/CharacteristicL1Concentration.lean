module

public import EllipticLaw.Appendix.WeightedCharacteristicIntegrability

/-! # Interval concentration from an integrable characteristic function -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem interval_characteristic_l1_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K r : ℝ} (hi : Integrable (fun t => ‖charFun μ t‖))
    (hb : (∫ t, ‖charFun μ t‖) ≤ K) (s : ℝ) :
    ‖∫ t in Set.Icc (-r) r, charFun μ (s-t)‖ ≤ K := by
  have hg := hi.comp_sub_left s
  calc
    _ ≤ ∫ t in Set.Icc (-r) r, ‖charFun μ (s-t)‖ := by
      apply norm_integral_le_of_norm_le hg.integrableOn
      exact ae_of_all _ (fun _ => le_rfl)
    _ ≤ ∫ t : ℝ, ‖charFun μ (s-t)‖ :=
      setIntegral_le_integral hg (ae_of_all _ fun _ => norm_nonneg _)
    _ = ∫ t : ℝ, ‖charFun μ t‖ := integral_sub_left_eq_self (fun t : ℝ => ‖charFun μ t‖) volume s
    _ ≤ K := hb

theorem concentration_of_characteristic_l1_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K r : ℝ} (hr : 0 < r) (hi : Integrable (fun t => ‖charFun μ t‖))
    (hb : (∫ t, ‖charFun μ t‖) ≤ K) :
    μ.real {x | |x| ≤ r⁻¹} ≤ 2/r*K := by
  have hs := small_interval_probability_le_sinc_square μ hr
  have hd := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Icc (-r) r))
    (C := K) (f := fun s => ∫ t in Set.Icc (-r) r, charFun μ (s-t))
    (ae_of_all _ (interval_characteristic_l1_bound μ hi hb))
  have hm : (volume.restrict (Set.Icc (-r) r)).real Set.univ = 2*r := by
    simp [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul, hr.le]
  rw [hm, double_interval_charFun_sinc_square μ hr, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hd
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  apply le_of_mul_le_mul_right (a := r^2) (a0 := hr2)
  calc
    μ.real {x | |x| ≤ r⁻¹} * r^2 ≤ (4 * ∫ x, Real.sinc (r*x)^2 ∂μ) * r^2 :=
      mul_le_mul_of_nonneg_right hs hr2.le
    _ ≤ 2*r*K := by nlinarith
    _ = (2/r*K)*r^2 := by field_simp

theorem shifted_concentration_of_characteristic_l1_bound (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {K r : ℝ} (hr : 0 < r)
    (hi : Integrable (fun t => ‖charFun μ t‖)) (hb : (∫ t, ‖charFun μ t‖) ≤ K) (a : ℝ) :
    μ.real {x | |x-a| ≤ r⁻¹} ≤ 2/r*K := by
  let ν := μ.map (fun x => x + (-a))
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have he : (fun t => ‖charFun ν t‖) = (fun t => ‖charFun μ t‖) := by
    funext t
    dsimp only [ν]
    rw [charFun_map_add_const, norm_mul]
    simp only [real_inner_comm, RCLike.inner_apply, conj_trivial, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hh := concentration_of_characteristic_l1_bound ν hr (he ▸ hi) (he ▸ hb)
  rw [map_measureReal_apply (by fun_prop) (by measurability)] at hh
  simpa only [Set.preimage_ofPred_eq, sub_eq_add_neg] using hh

end EllipticLaw
