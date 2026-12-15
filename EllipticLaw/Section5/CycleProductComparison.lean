module

public import EllipticLaw.Section5.CycleCoefficientBounds
public import EllipticLaw.Section5.ElementaryProductExpansion

/-! # Comparing the actual cycle permanent with a separable positive product -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} [NeZero m]

theorem midpoint_cycle_permanent_product_bounds (a : Fin m → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hMono : Antitone a)
    (hRatio : Antitone (fun j => a j / cycleMidpoint j))
    (L : ℕ) (c : Fin (L + 1)) {q : ℝ} (hq : 0 ≤ q) :
    let P := Matrix.permanent (weightedCycleProfile (finRotate (L + 1)) c
      (fun j => (a j / cycleMidpoint j) ^ L) + Matrix.diagonal (fun _ => q))
    let B := ∏ j : Fin m, (a j ^ L + q ^ (L + 1))
    Real.exp (-(m : ℝ)) * B ≤ (2 : ℝ) ^ m * P ∧
      P ≤ (m + 1 : ℝ) ^ L * (2 : ℝ) ^ m * B := by
  dsimp only
  rw [weighted_cycle_permanent_expansion, product_scalar_add_eq_elementary]
  simp only [Fintype.card_fin, ← pow_mul]
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K _
    have hh := mul_le_mul_of_nonneg_left
      (midpoint_cycle_coefficient_elementary_bounds a ha hMono hRatio L K.val
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ K.isLt)).1
      (pow_nonneg hq ((L + 1) * (m - K.val)))
    unfold midpointCycleCoefficient at hh
    convert hh using 1 <;> ring
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K _
    have hh := mul_le_mul_of_nonneg_left
      (midpoint_cycle_coefficient_elementary_bounds a ha hMono hRatio L K.val
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ K.isLt)).2
      (pow_nonneg hq ((L + 1) * (m - K.val)))
    unfold midpointCycleCoefficient at hh
    convert hh using 1 <;> ring

end EllipticLaw.Section5
