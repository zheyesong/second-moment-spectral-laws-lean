module

public import EllipticLaw.Appendix.CharacteristicHighPowers
public import EllipticLaw.Appendix.WeightedCharacteristicBounds

/-! # Uniform Fourier integrability for sums without a large weight -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem scaled_characteristic_high_power_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K w : ℝ} (hK : 0 ≤ K) (hw : w ≠ 0) (hb : |w| ≤ 1 / 2)
    (hPowers : ∀ q : ℝ, 4 ≤ q → Integrable (fun t => ‖charFun μ t‖ ^ q) ∧
      (∫ t, ‖charFun μ t‖ ^ q) ≤ K / Real.sqrt q) :
    Integrable (fun t => ‖charFun μ (w * t)‖ ^ ((w ^ 2)⁻¹)) ∧
      (∫ t, ‖charFun μ (w * t)‖ ^ ((w ^ 2)⁻¹)) ≤ K := by
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hq : (4 : ℝ) ≤ (w ^ 2)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hw2).mpr
    nlinarith [sq_abs w, abs_nonneg w]
  obtain ⟨hi, hbound⟩ := hPowers ((w ^ 2)⁻¹) hq
  have hf : Measurable (fun t => ‖charFun μ t‖ ^ ((w ^ 2)⁻¹)) := by fun_prop
  have hmap : Integrable (fun t => ‖charFun μ t‖ ^ ((w ^ 2)⁻¹))
      ((volume : Measure ℝ).map (w * ·)) := by
    rw [Real.map_volume_mul_left hw]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun t => ‖charFun μ (w * t)‖ ^ ((w ^ 2)⁻¹)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hmap
  refine ⟨hcomp, ?_⟩
  have he : (∫ t, ‖charFun μ (w * t)‖ ^ ((w ^ 2)⁻¹)) =
      |w⁻¹| * ∫ t, ‖charFun μ t‖ ^ ((w ^ 2)⁻¹) := by
    rw [← integral_map (by fun_prop : AEMeasurable (w * ·) volume) hf.aestronglyMeasurable,
      Real.map_volume_mul_left hw, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [he]
  calc
    _ ≤ |w⁻¹| * (K / Real.sqrt ((w ^ 2)⁻¹)) := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = K := by
      rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_inv]
      field_simp [abs_ne_zero.mpr hw]

theorem independent_weighted_char_integrable_of_small_weights {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (w : ι → ℝ) (hw : ∑ i, w i ^ 2 = 1) (hb : ∀ i, |w i| ≤ 1 / 2)
    {K : ℝ} (hK : 0 ≤ K)
    (hPowers : ∀ i (q : ℝ), 4 ≤ q → Integrable (fun t => ‖charFun (μ.map (X i)) t‖ ^ q) ∧
      (∫ t, ‖charFun (μ.map (X i)) t‖ ^ q) ≤ K / Real.sqrt q) :
    Integrable (fun t => ‖charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t‖) ∧
      (∫ t, ‖charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t‖) ≤ K := by
  classical
  letI : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  let G : ι → ℝ → ℝ := fun i t =>
    if w i = 0 then 1 else ‖charFun (μ.map (X i)) (w i * t)‖ ^ ((w i ^ 2)⁻¹)
  have hpow : ∀ i t, G i t ^ (w i ^ 2) = ‖charFun (μ.map (X i)) (w i * t)‖ := by
    intro i t
    by_cases hz : w i = 0
    · simp [G, hz, charFun_zero]
    · dsimp only [G]
      rw [if_neg hz, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (pow_ne_zero 2 hz), Real.rpow_one]
  have hterm : ∀ i, Integrable (fun t => w i ^ 2 * G i t) ∧
      (∫ t, w i ^ 2 * G i t) ≤ w i ^ 2 * K := by
    intro i
    by_cases hz : w i = 0
    · simp [hz]
    · obtain ⟨hgi, hgb⟩ := scaled_characteristic_high_power_bound (μ.map (X i)) hK hz (hb i) (hPowers i)
      have he : G i = (fun t => ‖charFun (μ.map (X i)) (w i * t)‖ ^ ((w i ^ 2)⁻¹)) := by
        funext t
        exact if_neg hz
      rw [he]
      refine ⟨hgi.const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgb (sq_nonneg _)
  have hpoint : ∀ t, ‖charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t‖ ≤ ∑ i, w i ^ 2 * G i t := by
    intro t
    have hh := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i => w i ^ 2) (fun i => G i t)
      (fun i _ => sq_nonneg _) hw (fun i _ => by dsimp [G]; split_ifs <;> positivity)
    simp_rw [hpow] at hh
    rwa [independent_weighted_charFun μ X hX hi w t, norm_prod]
  have hR : Integrable (fun t => ∑ i, w i ^ 2 * G i t) :=
    integrable_finset_sum _ (fun i _ => (hterm i).1)
  have hL : Integrable (fun t => ‖charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t‖) := by
    apply hR.mono' (by fun_prop)
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpoint t
  refine ⟨hL, ?_⟩
  calc
    _ ≤ ∫ t, ∑ i, w i ^ 2 * G i t := integral_mono hL hR hpoint
    _ = ∑ i, ∫ t, w i ^ 2 * G i t := integral_finset_sum _ (fun i _ => (hterm i).1)
    _ ≤ ∑ i, w i ^ 2 * K := Finset.sum_le_sum (fun i _ => (hterm i).2)
    _ = K := by rw [← Finset.sum_mul, hw, one_mul]

end EllipticLaw
