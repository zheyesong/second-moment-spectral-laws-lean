module

public import EllipticLaw.Basic

/-! # Appendix A.1: the weight of an oriented simple cycle -/

@[expose] public section

noncomputable section
open Complex
open scoped ComplexConjugate

namespace EllipticLaw

/-- `p = n₊(c)` and `q = n₋(c)`; a genuine cycle has length `p + q`. -/
def cycleWeight (κ : ℂ) (p q : ℕ) : ℝ :=
  1 + (κ ^ p * (conj κ) ^ q).re

theorem cycleWeight_deviation_le (κ : ℂ) (p q : ℕ) :
    |cycleWeight κ p q - 1| ≤ ‖κ‖ ^ (p + q) := by
  simpa [cycleWeight, norm_mul, norm_pow, norm_conj, pow_add] using
    abs_re_le_norm (κ ^ p * (conj κ) ^ q)

theorem cycleWeight_pos {κ : ℂ} (hκ : ‖κ‖ < 1) {p q : ℕ} (hk : 1 ≤ p + q) :
    0 < cycleWeight κ p q := by
  have hp : ‖κ‖ ^ (p + q) < 1 := pow_lt_one₀ (norm_nonneg _) hκ (by omega)
  have h := (abs_le.mp (cycleWeight_deviation_le κ p q)).1
  linarith

@[simp] theorem cycleWeight_zero {p q : ℕ} (hk : 1 ≤ p + q) :
    cycleWeight 0 p q = 1 := by
  have h : p ≠ 0 ∨ q ≠ 0 := by omega
  rcases h with h | h <;> simp [cycleWeight, zero_pow h]

/-- A coefficient-uniform logarithmic bound, before inserting the cycle activity. -/
theorem abs_log_one_add_le {u a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hu : |u| ≤ a) : |Real.log (1 + u)| ≤ a / (1 - a) := by
  have hd : 0 < 1 - a := by linarith
  have hw : 0 < 1 + u := by have := (abs_le.mp hu).1; linarith
  have hden : a ≤ a / (1 - a) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  apply abs_le.mpr
  constructor
  · have hl := Real.one_sub_inv_le_log_of_pos hd
    have heq : 1 - (1 - a)⁻¹ = -(a / (1 - a)) := by field_simp; ring
    rw [heq] at hl
    exact hl.trans (Real.log_le_log hd (by have := (abs_le.mp hu).1; linarith))
  · have hl := Real.log_le_sub_one_of_pos hw
    have := (abs_le.mp hu).2
    linarith

/-- Exponential decay of the long-cycle logarithmic correction in A.1. -/
theorem abs_log_cycleWeight_le {κ : ℂ} (hκ : ‖κ‖ < 1)
    {p q : ℕ} (hk : 1 ≤ p + q) :
    |Real.log (cycleWeight κ p q)| ≤ ‖κ‖ ^ (p + q) / (1 - ‖κ‖) := by
  have hr : 0 ≤ ‖κ‖ := norm_nonneg _
  have hpow : ‖κ‖ ^ (p + q) ≤ ‖κ‖ := by
    obtain ⟨k, heq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p + q ≠ 0)
    rw [heq, pow_succ]
    exact mul_le_of_le_one_left hr (pow_le_one₀ hr hκ.le)
  have hlt : ‖κ‖ ^ (p + q) < 1 := hpow.trans_lt hκ
  have h := abs_log_one_add_le (pow_nonneg hr _) hlt
    (cycleWeight_deviation_le κ p q)
  simp only [add_sub_cancel] at h
  exact h.trans (div_le_div_of_nonneg_left (pow_nonneg hr _)
    (by linarith) (by linarith))

end EllipticLaw
