module

public import EllipticLaw.Section5.CycleLogProductComparison

/-! # The separable product pressure and clipped quantile logarithms -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem log_add_max_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ Real.log (x + y) - Real.log (max x y) ∧
      Real.log (x + y) - Real.log (max x y) ≤ Real.log 2 := by
  have hm : 0 < max x y := hy.trans_le (le_max_right _ _)
  have hlo : max x y ≤ x + y := max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx)
  have hhi : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have hl := Real.log_le_log hm hlo
  have hu := Real.log_le_log (add_pos_of_nonneg_of_pos hx hy) hhi
  rw [Real.log_mul (by norm_num) hm.ne'] at hu
  constructor <;> linarith

theorem log_max_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (Real.log_le_log hx hxy)]
  · rw [max_eq_left hyx, max_eq_left (Real.log_le_log hy hyx)]

theorem cycle_product_term_max_log {a t : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : 0 < L) :
    Real.log (max (a ^ L) ((Real.exp t) ^ (L + 1))) =
      (L + 1 : ℝ) * scaledClippedQuantileLog (L / (L + 1 : ℝ)) t a := by
  have hA : (0 : ℝ) < L + 1 := by positivity
  by_cases ha0 : 0 < a
  · rw [log_max_of_pos (pow_pos ha0 _) (pow_pos (Real.exp_pos _) _),
      Real.log_pow, Real.log_pow, Real.log_exp]
    simp only [scaledClippedQuantileLog, if_pos ha0, Nat.cast_add, Nat.cast_one]
    rw [mul_max_of_nonneg _ _ hA.le, max_comm]
    congr 1
    field_simp
  · have haZ : a = 0 := le_antisymm (not_lt.mp ha0) ha
    rw [haZ, zero_pow (Nat.ne_of_gt hL), max_eq_right (pow_pos (Real.exp_pos _) _).le,
      Real.log_pow, Real.log_exp]
    simp only [scaledClippedQuantileLog, lt_self_iff_false, ite_false,
      Nat.cast_add, Nat.cast_one]

theorem cycle_product_term_clipping_error {a t : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : 0 < L) :
    0 ≤ Real.log (a ^ L + (Real.exp t) ^ (L + 1)) -
        (L + 1 : ℝ) * scaledClippedQuantileLog (L / (L + 1 : ℝ)) t a ∧
      Real.log (a ^ L + (Real.exp t) ^ (L + 1)) -
        (L + 1 : ℝ) * scaledClippedQuantileLog (L / (L + 1 : ℝ)) t a ≤ Real.log 2 := by
  simpa only [cycle_product_term_max_log ha hL] using
    (log_add_max_bounds (pow_nonneg ha L) (pow_pos (Real.exp_pos t) (L + 1)))

theorem cycle_product_pressure_clipping_error {m : ℕ} [NeZero m]
    (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) {L : ℕ} (hL : 0 < L) (t : ℝ) :
    |Real.log (∏ j : Fin m, (a j ^ L + (Real.exp t) ^ (L + 1))) /
        ((L + 1 : ℝ) * m) -
      (∑ j : Fin m, scaledClippedQuantileLog (L / (L + 1 : ℝ)) t (a j)) / m| ≤
        Real.log 2 / (L + 1 : ℝ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hA : (0 : ℝ) < L + 1 := by positivity
  have hPos (j : Fin m) : 0 < a j ^ L + (Real.exp t) ^ (L + 1) :=
    add_pos_of_nonneg_of_pos (pow_nonneg (ha j) L) (pow_pos (Real.exp_pos _) _)
  rw [Real.log_prod (fun j _ => (hPos j).ne')]
  have hSum := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (cycle_product_term_clipping_error (t := t) (ha j) hL).2)
  have hNonneg := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => (cycle_product_term_clipping_error (t := t) (ha j) hL).1)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum hNonneg
  have he : (∑ j : Fin m, Real.log (a j ^ L + (Real.exp t) ^ (L + 1))) /
      ((L + 1 : ℝ) * m) -
      (∑ j : Fin m, scaledClippedQuantileLog (L / (L + 1 : ℝ)) t (a j)) / m =
      ((∑ j : Fin m, Real.log (a j ^ L + (Real.exp t) ^ (L + 1))) -
        (L + 1 : ℝ) * ∑ j : Fin m,
          scaledClippedQuantileLog (L / (L + 1 : ℝ)) t (a j)) / ((L + 1 : ℝ) * m) := by
    field_simp
    <;> ring
  rw [he, abs_of_nonneg (div_nonneg hNonneg (mul_pos hA hm).le)]
  apply (div_le_iff₀ (mul_pos hA hm)).mpr
  convert hSum using 1 <;> field_simp <;> ring

end EllipticLaw.Section5
