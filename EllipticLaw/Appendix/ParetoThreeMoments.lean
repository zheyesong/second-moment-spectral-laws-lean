module

public import Mathlib.Probability.Distributions.Pareto
public import EllipticLaw.Appendix.GaussianDensity

/-! # A bounded-density law with finite second and infinite fourth moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def paretoThreeLaw : Measure ℝ := paretoMeasure 1 3

instance paretoThreeLaw_probability : IsProbabilityMeasure paretoThreeLaw :=
  isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)

theorem paretoThree_density_measurable : Measurable (paretoPDF 1 3) := by
  unfold paretoPDF
  exact (measurable_paretoPDFReal 1 3).ennreal_ofReal

theorem paretoThree_density_finite : ∀ x : ℝ, paretoPDF 1 3 x < ∞ :=
  fun _ => ENNReal.ofReal_lt_top

theorem paretoThree_density_power (p x : ℝ) :
    (paretoPDF 1 3 x).toReal * x ^ p =
      (Set.Ici (1 : ℝ)).indicator (fun x => 3 * x ^ (p - 4)) x := by
  by_cases hx : 1 ≤ x
  · have hxi : x ∈ Set.Ici (1 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, paretoPDF_of_le hx,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num only [Real.one_rpow, mul_one, show -(3 + 1 : ℝ) = -4 by norm_num]
    rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < x)]
    congr 1
    congr 1
    ring
  · have hxi : x ∉ Set.Ici (1 : ℝ) := hx
    rw [Set.indicator_of_notMem hxi, paretoPDF_of_lt (lt_of_not_ge hx)]
    simp

theorem paretoThree_rpow_integrable {p : ℝ} (hp : p < 3) :
    Integrable (fun x : ℝ => x ^ p) paretoThreeLaw := by
  rw [paretoThreeLaw, paretoMeasure,
    integrable_withDensity_iff_integrable_smul' paretoThree_density_measurable
      (ae_of_all _ paretoThree_density_finite)]
  simp_rw [smul_eq_mul, paretoThree_density_power]
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : p - 4 < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 3

theorem paretoThree_rpow_integral {p : ℝ} (hp : p < 3) :
    (∫ x : ℝ, x ^ p ∂paretoThreeLaw) = 3 / (3 - p) := by
  rw [paretoThreeLaw, paretoMeasure,
    integral_withDensity_eq_integral_toReal_smul paretoThree_density_measurable
      (ae_of_all _ paretoThree_density_finite)]
  simp_rw [smul_eq_mul, paretoThree_density_power]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 4 < -1) (by norm_num : (0 : ℝ) < 1)]
  norm_num
  have hden : p - 4 + 1 ≠ 0 := by linarith
  have hden' : -(p - 4 + 1) ≠ 0 := neg_ne_zero.mpr hden
  field_simp [show -3 + p ≠ 0 by linarith, show 3 - p ≠ 0 by linarith]
  <;> ring
  all_goals
    have hh : (-3 + p) * (-3 + p)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : -3 + p ≠ 0)
    nlinarith

theorem paretoThree_id_integrable : Integrable (fun x : ℝ => x) paretoThreeLaw := by
  simpa only [Real.rpow_one] using paretoThree_rpow_integrable (p := 1) (by norm_num)

theorem paretoThree_square_integrable : Integrable (fun x : ℝ => x ^ 2) paretoThreeLaw := by
  simpa only [Real.rpow_two] using paretoThree_rpow_integrable (p := 2) (by norm_num)

theorem paretoThree_mean : (∫ x : ℝ, x ∂paretoThreeLaw) = 3 / 2 := by
  convert paretoThree_rpow_integral (p := 1) (by norm_num) using 1 <;> norm_num

theorem paretoThree_secondMoment : (∫ x : ℝ, x ^ 2 ∂paretoThreeLaw) = 3 := by
  convert paretoThree_rpow_integral (p := 2) (by norm_num) using 1 <;> norm_num [Real.rpow_two]

theorem paretoThree_fourth_not_integrable :
    ¬ Integrable (fun x : ℝ => x ^ 4) paretoThreeLaw := by
  intro hi
  have he : (fun x : ℝ => x ^ 4) = (fun x : ℝ => x ^ (4 : ℝ)) := by
    funext x
    exact (Real.rpow_natCast x 4).symm
  rw [he, paretoThreeLaw, paretoMeasure,
    integrable_withDensity_iff_integrable_smul' paretoThree_density_measurable
      (ae_of_all _ paretoThree_density_finite)] at hi
  simp_rw [smul_eq_mul, paretoThree_density_power] at hi
  norm_num at hi
  have hc : IntegrableOn (fun _x : ℝ => (3 : ℝ)) (Set.Ici (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ici).mp hi
  have hbad := hc.mono_set (show Set.Ioi (1 : ℝ) ⊆ Set.Ici 1 from Set.Ioi_subset_Ici_self)
  apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := 0) (by norm_num)
  have heq : (fun x : ℝ => x ^ (0 : ℝ)) = (fun _x : ℝ => (1 / 3 : ℝ) * 3) := by
    funext x
    simp
  rw [heq]
  exact hbad.const_mul (1 / 3 : ℝ)

theorem paretoThree_bounded_density : paretoThreeLaw ≤ (3 : ℝ≥0∞) • volume := by
  rw [paretoThreeLaw, paretoMeasure, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [] with x
  rw [paretoPDF]
  have hthree : (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) := by norm_num
  rw [hthree]
  apply ENNReal.ofReal_le_ofReal
  change paretoPDFReal 1 3 x ≤ (3 : ℝ)
  unfold paretoPDFReal
  split_ifs with hx
  · norm_num only [Real.one_rpow, mul_one]
    have hh : x ^ (-4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    linarith
  · norm_num

end EllipticLaw
