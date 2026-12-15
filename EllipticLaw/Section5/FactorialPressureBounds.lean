module

public import EllipticLaw.Section5.MidpointProductBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! # The auxiliary factorial and falling-factorial pressure estimates -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fallingEndpointProduct_eq_descFactorial (m k : ℕ) :
    fallingEndpointProduct m k = (Nat.descFactorial m k : ℝ) / (m : ℝ) ^ k := by
  rw [fallingEndpointProduct, Finset.prod_div_distrib, Nat.descFactorial_eq_prod_range]
  simp only [Nat.cast_prod, Finset.prod_const, Finset.card_range]

theorem normalized_factorial_pos {m k : ℕ} (hm : 0 < m) :
    0 < (Nat.factorial k : ℝ) / (m : ℝ) ^ k := by positivity

theorem normalized_factorial_le_one {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    (Nat.factorial k : ℝ) / (m : ℝ) ^ k ≤ 1 := by
  apply (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) ^ k)).mpr
  exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)

theorem normalized_factorial_log_bounds {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    -(m : ℝ) ≤ Real.log ((Nat.factorial k : ℝ) / (m : ℝ) ^ k) ∧
      Real.log ((Nat.factorial k : ℝ) / (m : ℝ) ^ k) ≤ 0 := by
  have hPos := normalized_factorial_pos (k := k) hm
  constructor
  · by_cases hk0 : k = 0
    · simp only [hk0, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Real.log_one]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hFac : (k : ℝ) * Real.log k - k ≤ Real.log (Nat.factorial k : ℝ) := by
      simpa only [Real.sum_log_eq_log_factorial] using (Real.le_sum_log_nat (N := k))
    have hLog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hmR hkR)) hkR.le
    rw [Real.log_div hmR.ne' hkR.ne'] at hLog
    have he : (k : ℝ) * ((m : ℝ) / k - 1) = m - k := by field_simp <;> ring
    rw [he] at hLog
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    nlinarith
  · exact Real.log_nonpos hPos.le (normalized_factorial_le_one hm hk)

end EllipticLaw.Section5
