module

public import EllipticLaw.Appendix.DensitySublevelBounds

/-! # Appendix A.3: a genuine coefficient-uniform scalar quadratic small-ball bound -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- In one real support coordinate, bounded density and a second moment suffice.
The constant is uniform in the complex linear/quadratic coefficients and the shift. -/
theorem scalar_quadratic_probability_delta_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (hμ : Integrable (fun t : ℝ => t ^ 2) μ) (a b c : ℂ)
    (hcoeff : 1 ≤ ‖a‖ + ‖b‖) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {t : ℝ | ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ δ ^ 5} ≤
      (12 * (D : ℝ) + ∫ t : ℝ, t ^ 2 ∂μ) * δ ^ 2 := by
  let M := ∫ t : ℝ, t ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  by_cases hlarge : δ / 8 ≤ ‖a‖
  · have ha0 : 0 < ‖a‖ := (div_pos hδ (by norm_num : (0 : ℝ) < 8)).trans_le hlarge
    have ha : a ≠ 0 := norm_pos_iff.mp ha0
    have hratio : δ ^ 5 / ‖a‖ ≤ 8 * (δ ^ 2) ^ 2 := by
      apply (div_le_iff₀ ha0).mpr
      have hh := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 8 * δ ^ 4 by positivity)
      nlinarith
    have hr : Real.sqrt (δ ^ 5 / ‖a‖) ≤ 3 * δ ^ 2 := by
      have hq : 0 ≤ δ ^ 5 / ‖a‖ := by positivity
      nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (δ ^ 5 / ‖a‖), sq_nonneg (δ ^ 2)]
    have hv : volume {t : ℝ | ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ δ ^ 5} ≤
        ENNReal.ofReal (12 * δ ^ 2) :=
      (quadratic_sublevel_volume_le a b c ha (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hp := density_measureReal_le_of_volume_le μ volume hD (show 0 ≤ 12 * δ ^ 2 by positivity) hv
    nlinarith [mul_nonneg hM (sq_nonneg δ)]
  · have hsmall : ‖a‖ < δ / 8 := lt_of_not_ge hlarge
    let R := δ⁻¹
    have hR : 0 < R := inv_pos.mpr hδ
    have hRa : 2 * R * ‖a‖ ≤ 1 / 4 := by
      calc
        _ ≤ 2 * R * (δ / 8) := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
        _ = _ := by dsimp only [R]; field_simp [hδ.ne']; ring
    have hb : (7 : ℝ) / 8 ≤ ‖b‖ := by linarith
    have hslope : (1 : ℝ) / 2 ≤ ‖b‖ - 2 * R * ‖a‖ := by linarith
    have hv : volume (Set.Icc (-R) R ∩ {t : ℝ | ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ δ ^ 5}) ≤
        ENNReal.ofReal (8 * δ ^ 5) := by
      have hh := quadratic_interval_sublevel_volume_le a b c (by norm_num : (0 : ℝ) < 1 / 2) hslope (s := δ ^ 5)
      have hval : 4 * δ ^ 5 / (1 / 2 : ℝ) = 8 * δ ^ 5 := by ring
      simpa only [hval] using! hh
    have hp := scalar_density_interval_probability_bound μ hD hμ _ hR (show 0 ≤ 8 * δ ^ 5 by positivity) hv
    have htail : M / R ^ 2 = M * δ ^ 2 := by dsimp only [R]; field_simp [hδ.ne']
    have hpow : δ ^ 5 ≤ δ ^ 2 := by
      have hh := pow_le_pow_left₀ hδ.le hδ1 3
      have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg δ)
      nlinarith
    have hterm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 8 * (D : ℝ) by positivity)
    change μ.real _ ≤ _ at hp
    change μ.real _ ≤ (12 * (D : ℝ) + M) * δ ^ 2
    change μ.real _ ≤ (D : ℝ) * (8 * δ ^ 5) + M / R ^ 2 at hp
    rw [htail] at hp
    nlinarith [D.coe_nonneg, sq_nonneg δ]

/-- The scalar coefficient-uniform small-ball exponent `2/5` is stronger than the
one-block exponent `1/6` required in A.3. Higher-dimensional blocks remain separate. -/
theorem scalar_quadratic_powerSmallBall (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (hμ : Integrable (fun t : ℝ => t ^ 2) μ) (a b c : ℂ)
    (hcoeff : 1 ≤ ‖a‖ + ‖b‖) :
    HasPowerSmallBall μ (fun t : ℝ => a * (t : ℂ) ^ 2 + b * (t : ℂ) + c)
      (12 * (D : ℝ) + ∫ t : ℝ, t ^ 2 ∂μ) (2 / 5) := by
  intro s hs hs1
  let δ := s ^ (1 / 5 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hs _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hs.le hs1.le (by norm_num)
  have hδ5 : δ ^ 5 = s := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hδ2 : δ ^ 2 = s ^ (2 / 5 : ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hp := scalar_quadratic_probability_delta_bound μ hD hμ a b c hcoeff hδ hδ1
  rw [hδ5, hδ2] at hp
  rw [← ofReal_measureReal (μ := μ) (s := {t : ℝ | ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ s})]
  exact ENNReal.ofReal_le_ofReal hp

end EllipticLaw
