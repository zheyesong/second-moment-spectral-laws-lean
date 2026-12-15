module

public import EllipticLaw.Appendix.ProjectionFourthFourier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # High characteristic powers have Gaussian-scale integral bounds -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem characteristic_power_gaussian_fourth_domination (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ t, ‖charFun μ t‖ ≤ Real.exp (-c * min (t ^ 2) 1))
    {q : ℝ} (hq : 4 ≤ q) (t : ℝ) :
    ‖charFun μ t‖ ^ q ≤ Real.exp (-(c * q) * t ^ 2) +
      Real.exp (-c * (q - 4)) * ‖charFun μ t‖ ^ 4 := by
  have hq0 : 0 ≤ q := by linarith
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have hh := hgap t
    rw [min_eq_left ht2] at hh
    have hp := Real.rpow_le_rpow (norm_nonneg _) hh hq0
    rw [← Real.exp_mul] at hp
    have he : Real.exp ((-c * t ^ 2) * q) = Real.exp (-(c * q) * t ^ 2) := by congr 1; ring
    rw [he] at hp
    exact hp.trans (le_add_of_nonneg_right (by positivity))
  · have ht2 : 1 ≤ t ^ 2 := by nlinarith [lt_of_not_ge ht, sq_abs t, abs_nonneg t]
    have hh := hgap t
    rw [min_eq_right ht2, mul_one] at hh
    by_cases hz : ‖charFun μ t‖ = 0
    · rw [hz, Real.zero_rpow (by linarith : q ≠ 0)]
      positivity
    · have hp : 0 < ‖charFun μ t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have he : ‖charFun μ t‖ ^ q = ‖charFun μ t‖ ^ 4 * ‖charFun μ t‖ ^ (q - 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hp]
        congr 1
        norm_num
      have hb := Real.rpow_le_rpow (norm_nonneg _) hh (show 0 ≤ q - 4 by linarith)
      rw [← Real.exp_mul] at hb
      rw [he]
      have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖charFun μ t‖ ^ 4 by positivity)
      nlinarith [Real.exp_pos (-(c * q) * t ^ 2)]

theorem exponential_high_power_tail {c q : ℝ} (hc : 0 < c) (hq : 1 ≤ q) :
    Real.exp (-c * (q - 4)) ≤ Real.exp (4 * c) / (c * Real.sqrt q) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq : Real.sqrt q ≤ q := by
    have hh := Real.sq_sqrt hq0.le
    nlinarith [Real.sqrt_nonneg q]
  have he : c * Real.sqrt q ≤ Real.exp (c * q) := by
    have hh := Real.add_one_le_exp (c * q)
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(c * q))).le
  have hprod : Real.exp (c * q) * Real.exp (-(c * q)) = 1 := by rw [← Real.exp_add]; simp
  rw [hprod] at hm
  have hf : Real.exp (-c * (q - 4)) = Real.exp (4 * c) * Real.exp (-(c * q)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (le_div_iff₀ (mul_pos hc hs)).mpr
  rw [hf]
  have hh := mul_le_mul_of_nonneg_left hm (Real.exp_pos (4 * c)).le
  nlinarith

theorem characteristic_high_power_integral_bound {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ t, ‖charFun μ t‖ ≤ Real.exp (-c * min (t ^ 2) 1)) →
      Integrable (fun t => ‖charFun μ t‖ ^ 4) → (∫ t, ‖charFun μ t‖ ^ 4) ≤ A →
      ∀ q : ℝ, 4 ≤ q → Integrable (fun t => ‖charFun μ t‖ ^ q) ∧
        (∫ t, ‖charFun μ t‖ ^ q) ≤ K / Real.sqrt q := by
  let K := Real.sqrt (Real.pi / c) + A * Real.exp (4 * c) / c + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro μ _ hgap hi4 hb4 q hq
  have hq0 : 0 < q := by linarith
  have hcq : 0 < c * q := mul_pos hc hq0
  have hG := integrable_exp_neg_mul_sq hcq
  have hR : Integrable (fun t => Real.exp (-(c * q) * t ^ 2) +
      Real.exp (-c * (q - 4)) * ‖charFun μ t‖ ^ 4) := hG.add (hi4.const_mul _)
  have hi : Integrable (fun t => ‖charFun μ t‖ ^ q) := by
    apply hR.mono' (by fun_prop)
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact characteristic_power_gaussian_fourth_domination μ hc.le hgap hq t
  refine ⟨hi, ?_⟩
  have hroot : Real.sqrt (Real.pi / (c * q)) = Real.sqrt (Real.pi / c) / Real.sqrt q := by
    rw [show Real.pi / (c * q) = (Real.pi / c) / q by field_simp,
      Real.sqrt_div (by positivity)]
  have htail := exponential_high_power_tail hc (show 1 ≤ q by linarith)
  calc
    _ ≤ ∫ t, Real.exp (-(c * q) * t ^ 2) + Real.exp (-c * (q - 4)) * ‖charFun μ t‖ ^ 4 :=
      integral_mono hi hR (characteristic_power_gaussian_fourth_domination μ hc.le hgap hq)
    _ = Real.sqrt (Real.pi / (c * q)) + Real.exp (-c * (q - 4)) * ∫ t, ‖charFun μ t‖ ^ 4 := by
      rw [integral_add hG (hi4.const_mul _), integral_const_mul, integral_gaussian]
    _ ≤ Real.sqrt (Real.pi / c) / Real.sqrt q +
        (Real.exp (4 * c) / (c * Real.sqrt q)) * A := by
      rw [hroot]
      have hh := mul_le_mul htail hb4 (integral_nonneg (fun _ => by positivity)) (by positivity)
      linarith
    _ ≤ _ := by
      dsimp [K]
      have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      field_simp
      <;> nlinarith

end EllipticLaw
