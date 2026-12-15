module

public import EllipticLaw.Section5.RadialQuantile
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # the uniform clipping error in the cycle-pressure asymptotics. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem max_scaled_nonpositive_error {a t u : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : u ≤ 0) :
    |max t (a * u) - max t u| ≤ |t| * (1 - a) := by
  have hua : u ≤ a * u := by nlinarith
  have hMax : max t u ≤ max t (a * u) := max_le_max le_rfl hua
  rw [abs_of_nonneg (sub_nonneg.mpr hMax)]
  by_cases hut : u ≤ t
  · rw [max_eq_left hut]
    by_cases haut : a * u ≤ t
    · rw [max_eq_left haut, sub_self]
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ha1)
    · rw [max_eq_right (not_le.mp haut).le]
      have hh := mul_le_mul_of_nonneg_left hut ha
      have hab := mul_le_mul_of_nonneg_right (neg_le_abs t) (sub_nonneg.mpr ha1)
      nlinarith
  · rw [max_eq_right (not_le.mp hut).le, max_eq_right ((not_le.mp hut).le.trans hua)]
    have hh := mul_le_mul_of_nonneg_left (not_le.mp hut).le (sub_nonneg.mpr ha1)
    have hab := mul_le_mul_of_nonneg_right (neg_le_abs t) (sub_nonneg.mpr ha1)
    nlinarith

def clippedQuantileLog (t q : ℝ) : ℝ := if 0 < q then max t (Real.log q) else t

def scaledClippedQuantileLog (a t q : ℝ) : ℝ := if 0 < q then max t (a * Real.log q) else t

theorem scaledClippedQuantileLog_error {a t q : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq1 : q ≤ 1) :
    |scaledClippedQuantileLog a t q - clippedQuantileLog t q| ≤ |t| * (1 - a) := by
  by_cases hq : 0 < q
  · simp only [scaledClippedQuantileLog, clippedQuantileLog, if_pos hq]
    exact max_scaled_nonpositive_error ha ha1 (Real.log_nonpos hq.le hq1)
  · simp only [scaledClippedQuantileLog, clippedQuantileLog, if_neg hq, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ha1)

theorem cycle_pressure_exponent_clipping_error (L : ℕ) (t q : ℝ) (hq1 : q ≤ 1) :
    |scaledClippedQuantileLog (L / (L + 1 : ℝ)) t q - clippedQuantileLog t q| ≤ |t| / (L + 1 : ℝ) := by
  have hd : (0 : ℝ) < L + 1 := by positivity
  have ha : 0 ≤ (L : ℝ) / (L + 1) := by positivity
  have ha1 : (L : ℝ) / (L + 1) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hh := scaledClippedQuantileLog_error (t := t) ha ha1 hq1
  have he : |t| * (1 - (L : ℝ) / (L + 1)) = |t| / (L + 1) := by
    field_simp
    <;> ring
  rwa [he] at hh

theorem cycle_pressure_average_clipping_error {I : Type*} [Fintype I] [Nonempty I]
    (L : ℕ) (t : ℝ) (q : I → ℝ) (hq : ∀ i, q i ≤ 1) :
    |((∑ i, scaledClippedQuantileLog (L / (L + 1 : ℝ)) t (q i)) / Fintype.card I) -
      ((∑ i, clippedQuantileLog t (q i)) / Fintype.card I)| ≤ |t| / (L + 1 : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cycle_pressure_exponent_clipping_error L t (q i) (hq i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hh

end EllipticLaw.Section5
