module

public import EllipticLaw.Section4.SmoothedEntryTruncation
public import Mathlib.Probability.Distributions.Bernoulli

/-! # A concrete rare-sign multiplier with unit second and zero third moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def thirdMultiplierIndex (m : ℕ) : ℝ := (m : ℝ) + 1
def thirdMultiplierRareProbability (m : ℕ) : ℝ := 1 / (thirdMultiplierIndex m ^ 3 + 1)
def thirdMultiplierScale (m : ℕ) : ℝ := Real.sqrt (1 - entryNoiseRadius m + entryNoiseRadius m ^ 2)

theorem thirdMultiplierIndex_ge_one (m : ℕ) : 1 ≤ thirdMultiplierIndex m := by
  unfold thirdMultiplierIndex
  linarith [Nat.cast_nonneg m (α := ℝ)]

theorem thirdMultiplierIndex_pos (m : ℕ) : 0 < thirdMultiplierIndex m :=
  zero_lt_one.trans_le (thirdMultiplierIndex_ge_one m)

theorem thirdMultiplierRareProbability_pos (m : ℕ) : 0 < thirdMultiplierRareProbability m := by
  unfold thirdMultiplierRareProbability
  have hk := thirdMultiplierIndex_pos m
  positivity

theorem thirdMultiplierRareProbability_le_one (m : ℕ) : thirdMultiplierRareProbability m ≤ 1 := by
  unfold thirdMultiplierRareProbability
  have hk := thirdMultiplierIndex_pos m
  apply (div_le_one (by positivity : 0 < thirdMultiplierIndex m ^ 3 + 1)).mpr
  linarith [pow_nonneg hk.le 3]

def thirdMultiplierParameter (m : ℕ) : unitInterval :=
  ⟨1 - thirdMultiplierRareProbability m, sub_nonneg.mpr (thirdMultiplierRareProbability_le_one m),
    sub_le_self _ (thirdMultiplierRareProbability_pos m).le⟩

def thirdMultiplierLaw (m : ℕ) : Measure ℝ :=
  bernoulliMeasure (thirdMultiplierScale m) (-thirdMultiplierIndex m * thirdMultiplierScale m) (thirdMultiplierParameter m)

instance thirdMultiplierLaw_probability (m : ℕ) : IsProbabilityMeasure (thirdMultiplierLaw m) := by
  unfold thirdMultiplierLaw
  infer_instance

theorem thirdMultiplierScale_square (m : ℕ) :
    thirdMultiplierScale m ^ 2 = 1 - entryNoiseRadius m + entryNoiseRadius m ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [sq_nonneg (entryNoiseRadius m - 1 / 2)]

theorem thirdMultiplierScale_pos (m : ℕ) : 0 < thirdMultiplierScale m := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (entryNoiseRadius m - 1 / 2)]

theorem thirdMultiplierScale_half_le (m : ℕ) : 1 / 2 ≤ thirdMultiplierScale m := by
  have hs := thirdMultiplierScale_square m
  have hp := thirdMultiplierScale_pos m
  nlinarith [sq_nonneg (entryNoiseRadius m - 1 / 2)]

theorem thirdMultiplierScale_le_one (m : ℕ) : thirdMultiplierScale m ≤ 1 := by
  have hs := thirdMultiplierScale_square m
  have hr : 0 ≤ entryNoiseRadius m := (entryNoiseRadius_pos m).le
  have hr1 : entryNoiseRadius m ≤ 1 := by
    unfold entryNoiseRadius
    apply (div_le_one (by positivity : 0 < (m : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg m (α := ℝ)]
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1), thirdMultiplierScale_pos m]

theorem thirdMultiplier_integral (m : ℕ) (f : ℝ → ℝ) :
    (∫ h, f h ∂thirdMultiplierLaw m) =
      (1 - thirdMultiplierRareProbability m) * f (thirdMultiplierScale m) +
        thirdMultiplierRareProbability m * f (-thirdMultiplierIndex m * thirdMultiplierScale m) := by
  rw [thirdMultiplierLaw, integral_bernoulliMeasure]
  change (1 - thirdMultiplierRareProbability m) * f (thirdMultiplierScale m) +
    (1 - (1 - thirdMultiplierRareProbability m)) * f (-thirdMultiplierIndex m * thirdMultiplierScale m) = _
  ring

theorem thirdMultiplier_secondMoment (m : ℕ) : (∫ h, h ^ 2 ∂thirdMultiplierLaw m) = 1 := by
  rw [thirdMultiplier_integral]
  change (1 - thirdMultiplierRareProbability m) * thirdMultiplierScale m ^ 2 +
    thirdMultiplierRareProbability m * (-thirdMultiplierIndex m * thirdMultiplierScale m) ^ 2 = 1
  rw [mul_pow, neg_sq, thirdMultiplierScale_square]
  dsimp only [thirdMultiplierRareProbability, thirdMultiplierIndex, entryNoiseRadius]
  field_simp <;> ring

theorem thirdMultiplier_thirdMoment (m : ℕ) : (∫ h, h ^ 3 ∂thirdMultiplierLaw m) = 0 := by
  rw [thirdMultiplier_integral]
  change (1 - thirdMultiplierRareProbability m) * thirdMultiplierScale m ^ 3 +
    thirdMultiplierRareProbability m * (-thirdMultiplierIndex m * thirdMultiplierScale m) ^ 3 = 0
  unfold thirdMultiplierRareProbability
  have hk := thirdMultiplierIndex_pos m
  have hden : thirdMultiplierIndex m ^ 3 + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hden] <;> ring

theorem thirdMultiplier_mean (m : ℕ) : (∫ h : ℝ, h ∂thirdMultiplierLaw m) =
    thirdMultiplierScale m * (1 - (thirdMultiplierIndex m + 1) * thirdMultiplierRareProbability m) := by
  rw [thirdMultiplier_integral]
  ring

theorem thirdMultiplier_ae_of_atoms (m : ℕ) {P : ℝ → Prop} (hP : MeasurableSet {h | P h})
    (h₁ : P (thirdMultiplierScale m)) (h₂ : P (-thirdMultiplierIndex m * thirdMultiplierScale m)) :
    ∀ᵐ h ∂thirdMultiplierLaw m, P h := by
  apply ae_iff.mpr
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ hP.compl (not_not.mpr h₁) (not_not.mpr h₂)

theorem thirdMultiplier_norm_bounds (m : ℕ) :
    ∀ᵐ h ∂thirdMultiplierLaw m, 1 / 2 ≤ |h| ∧ |h| ≤ thirdMultiplierIndex m * thirdMultiplierScale m := by
  apply thirdMultiplier_ae_of_atoms m (by measurability)
  · rw [abs_of_pos (thirdMultiplierScale_pos m)]
    exact ⟨thirdMultiplierScale_half_le m,
      by nlinarith [thirdMultiplierIndex_ge_one m, thirdMultiplierScale_pos m]⟩
  · simp only [abs_mul, abs_neg, abs_of_pos (thirdMultiplierIndex_pos m), abs_of_pos (thirdMultiplierScale_pos m)]
    exact ⟨(thirdMultiplierScale_half_le m).trans (by nlinarith [thirdMultiplierIndex_ge_one m, thirdMultiplierScale_pos m]), le_rfl⟩

end EllipticLaw.Section4
