module

public import EllipticLaw.Section4.ThirdMomentMultiplier

/-! # The third-moment multiplier converges to one in mean square -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem thirdMultiplierScale_tendsto_one : Tendsto thirdMultiplierScale atTop (nhds 1) := by
  have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub entryNoiseRadius_tendsto_zero).add
    (entryNoiseRadius_tendsto_zero.pow 2)
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  simpa only [thirdMultiplierScale, Real.sqrt_one] using! hh.sqrt

theorem thirdMultiplier_rareFactor_bound (m : ℕ) :
    (thirdMultiplierIndex m + 1) * thirdMultiplierRareProbability m ≤ 2 * entryNoiseRadius m ^ 2 := by
  let k := thirdMultiplierIndex m
  have hk : 0 < k := thirdMultiplierIndex_pos m
  have hk1 : 1 ≤ k := thirdMultiplierIndex_ge_one m
  have he : entryNoiseRadius m = 1 / k := rfl
  rw [he]
  change (k + 1) * (1 / (k ^ 3 + 1)) ≤ 2 * (1 / k) ^ 2
  have hright : 2 * (1 / k) ^ 2 = 2 / k ^ 2 := by ring
  rw [hright, mul_one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < k ^ 3 + 1) (by positivity : 0 < k ^ 2)).mpr
  nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk1)]

theorem thirdMultiplier_rareFactor_tendsto_zero :
    Tendsto (fun m => (thirdMultiplierIndex m + 1) * thirdMultiplierRareProbability m) atTop (nhds 0) := by
  have hh := (entryNoiseRadius_tendsto_zero.pow 2).const_mul 2
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
  apply squeeze_zero _ thirdMultiplier_rareFactor_bound hh
  intro m
  have hk := thirdMultiplierIndex_pos m
  have hp := thirdMultiplierRareProbability_pos m
  positivity

theorem thirdMultiplier_mean_tendsto_one : Tendsto (fun m => ∫ h : ℝ, h ∂thirdMultiplierLaw m) atTop (nhds 1) := by
  have hh := thirdMultiplierScale_tendsto_one.mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub thirdMultiplier_rareFactor_tendsto_zero)
  simp only [sub_zero, mul_one] at hh
  simp_rw [thirdMultiplier_mean]
  exact hh

theorem thirdMultiplier_meanSquare_one (m : ℕ) :
    (∫ h : ℝ, (h - 1) ^ 2 ∂thirdMultiplierLaw m) = 2 - 2 * ∫ h : ℝ, h ∂thirdMultiplierLaw m := by
  have h₂ := thirdMultiplier_secondMoment m
  rw [thirdMultiplier_integral] at h₂
  rw [thirdMultiplier_integral, thirdMultiplier_integral]
  change (1 - thirdMultiplierRareProbability m) * (thirdMultiplierScale m - 1) ^ 2 +
    thirdMultiplierRareProbability m * (-thirdMultiplierIndex m * thirdMultiplierScale m - 1) ^ 2 =
    2 - 2 * ((1 - thirdMultiplierRareProbability m) * thirdMultiplierScale m +
      thirdMultiplierRareProbability m * (-thirdMultiplierIndex m * thirdMultiplierScale m))
  calc
    _ = ((1 - thirdMultiplierRareProbability m) * thirdMultiplierScale m ^ 2 +
      thirdMultiplierRareProbability m * (-thirdMultiplierIndex m * thirdMultiplierScale m) ^ 2) -
      2 * ((1 - thirdMultiplierRareProbability m) * thirdMultiplierScale m +
        thirdMultiplierRareProbability m * (-thirdMultiplierIndex m * thirdMultiplierScale m)) + 1 := by ring
    _ = _ := by rw [h₂]; ring

theorem thirdMultiplier_meanSquare_tendsto_zero :
    Tendsto (fun m => ∫ h : ℝ, (h - 1) ^ 2 ∂thirdMultiplierLaw m) atTop (nhds 0) := by
  simp_rw [thirdMultiplier_meanSquare_one]
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2)).sub
    (thirdMultiplier_mean_tendsto_one.const_mul 2)
  simpa only [mul_one, sub_self] using hh

end EllipticLaw.Section4
