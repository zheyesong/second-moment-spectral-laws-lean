module

public import EllipticLaw.Section4.PressureLimitRecovery

/-! # A bounded scaled entropy forces vanishing finite-dimensional escape mass -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

theorem mul_log_self_add_one_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * Real.log x + 1 := by
  have hh := entropyGap_nonneg hx zero_lt_one
  simp only [entropyGap, div_one] at hh
  linarith

theorem linear_le_entropy_plus_exponential {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M) :
    M * x ≤ M * Real.exp M + x * Real.log x + 1 := by
  by_cases h : x ≤ Real.exp M
  · have hh := mul_le_mul_of_nonneg_left h hM.le
    linarith [mul_log_self_add_one_nonneg hx]
  · have hx0 : 0 < x := (Real.exp_pos M).trans (lt_of_not_ge h)
    have hl := Real.log_le_log (Real.exp_pos M) (le_of_not_ge h)
    rw [Real.log_exp] at hl
    have hh := mul_le_mul_of_nonneg_left hl hx
    nlinarith [Real.exp_pos M]

theorem finite_scaled_entropy_escape (α : ℕ → ℝ) (hα : ∀ n, 0 ≤ α n)
    (hZero : Tendsto α atTop (nhds 0)) (x : ℕ → ι → ℝ) (hx : ∀ n i, 0 ≤ x n i)
    (B : ℝ) (hBound : ∀ n, α n * ∑ i, x n i * Real.log (x n i) ≤ B) :
    Tendsto (fun n => α n * ∑ i, x n i) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (mul_nonneg (hα n) (Finset.sum_nonneg (fun i _ => hx n i))))
  · intro ε hε
    let M := 4 * (max B 0 + 1) / ε
    have hM : 0 < M := by dsimp only [M]; positivity
    have hEq : M * ε = 4 * (max B 0 + 1) := by
      dsimp only [M]
      field_simp
    have hBM : B / M < ε / 4 := (div_lt_iff₀ hM).mpr (by nlinarith [le_max_left B 0])
    let C := (Fintype.card ι : ℝ) * (M * Real.exp M + 1)
    have hErr : Tendsto (fun n => α n * C / M) atTop (nhds 0) := by
      simpa only [zero_mul, zero_div] using! (hZero.mul_const C).div_const M
    filter_upwards [hErr.eventually (eventually_lt_nhds (show 0 < ε / 2 by positivity))] with n hn
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => linear_le_entropy_plus_exponential (hx n i) hM)
    have hs' : M * (∑ i, x n i) ≤ C + ∑ i, x n i * Real.log (x n i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      dsimp only [C]
      rw [Finset.mul_sum]
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hs' (hα n)
    have hMain : α n * (∑ i, x n i) ≤ (α n * C + B) / M := by
      apply (le_div_iff₀ hM).mpr
      nlinarith [hBound n]
    rw [add_div] at hMain
    linarith

end EllipticLaw.Section4
