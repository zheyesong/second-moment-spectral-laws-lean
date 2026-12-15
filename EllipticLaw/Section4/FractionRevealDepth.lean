module

public import EllipticLaw.Section4.NormalizedEntropyErrors
public import Mathlib.Algebra.Order.Floor.Ring

/-! # The reveal depth ceiling(c N) and its covariance budget -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def fractionRevealDepth (c : ℝ) (n : ℕ) : ℕ := Nat.ceil (c * (n + 1 : ℝ))

theorem fractionRevealDepth_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < fractionRevealDepth c n :=
  Nat.ceil_pos.mpr (mul_pos hc (by positivity))

theorem fractionRevealDepth_lower (c : ℝ) (n : ℕ) :
    c * (n + 1 : ℝ) ≤ (fractionRevealDepth c n : ℝ) := Nat.le_ceil _

theorem fractionRevealDepth_upper {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (fractionRevealDepth c n : ℝ) ≤ (c + 1) * (n + 1 : ℝ) := by
  have hh := Nat.ceil_lt_add_one (mul_nonneg hc (by positivity : (0 : ℝ) ≤ n + 1))
  change (fractionRevealDepth c n : ℝ) < c * (n + 1 : ℝ) + 1 at hh
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem fractionRevealDepth_information_bound {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (fractionRevealDepth c n : ℝ) * Real.log 2 ≤
      c * (n + 1 : ℝ) * Real.log 2 + Real.log 2 := by
  have hh := (Nat.ceil_lt_add_one (mul_nonneg hc (by positivity : (0 : ℝ) ≤ n + 1))).le
  change (fractionRevealDepth c n : ℝ) ≤ c * (n + 1 : ℝ) + 1 at hh
  have hm := mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

theorem fractionRevealDepth_covariance_bound {c : ℝ} (hc : 0 < c) (n : ℕ)
    (P : FiniteLaw (Equiv.Perm (Fin (n + 1)))) :
    randomRevealAverage P permutationActivityBit (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)
      (fun Q => profileFrobeniusSq (activityCovariance Q)) ≤
        (n + 1 : ℝ) * (Real.log 2 / (8 * c)) := by
  have hh := permutation_reveal_covariance_bound P (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hh
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hd : 0 < 8 * (c * (n + 1 : ℝ)) := by positivity
  have hden := mul_le_mul_of_nonneg_left (fractionRevealDepth_lower c n) (by norm_num : (0 : ℝ) ≤ 8)
  have hq := div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg (n + 1 : ℝ)) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) hd hden
  apply hh.trans
  apply hq.trans_eq
  field_simp
  <;> ring

end EllipticLaw.Section4
