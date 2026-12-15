module

public import EllipticLaw.Section5.CycleProductComparison

/-! # A uniform logarithmic error for the block-cycle product comparison -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cycle_log_product_bounds {m L : ℕ} (hm : 0 < m) {P B : ℝ} (hB : 0 < B)
    (hLo : Real.exp (-(m : ℝ)) * B ≤ (2 : ℝ) ^ m * P)
    (hHi : P ≤ (m + 1 : ℝ) ^ L * (2 : ℝ) ^ m * B) :
    0 < P ∧ -(m : ℝ) * (1 + Real.log 2) ≤ Real.log P - Real.log B ∧
      Real.log P - Real.log B ≤ (L : ℝ) * Real.log (m + 1 : ℝ) + m * Real.log 2 := by
  have hP : 0 < P := by
    by_contra hh
    have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      (not_lt.mp hh)
    have hp := mul_pos (Real.exp_pos (-(m : ℝ))) hB
    linarith
  have hlo := Real.log_le_log (mul_pos (Real.exp_pos (-(m : ℝ))) hB) hLo
  have hhi := Real.log_le_log hP hHi
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp,
    Real.log_mul (by positivity) hP.ne', Real.log_pow] at hlo
  rw [Real.log_mul (by positivity) hB.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hhi
  exact ⟨hP, by linarith, by linarith⟩

theorem cycle_normalized_log_product_error {m L : ℕ} (hm : 0 < m) {P B : ℝ} (hB : 0 < B)
    (hLo : Real.exp (-(m : ℝ)) * B ≤ (2 : ℝ) ^ m * P)
    (hHi : P ≤ (m + 1 : ℝ) ^ L * (2 : ℝ) ^ m * B) :
    |Real.log P / ((L + 1 : ℝ) * m) - Real.log B / ((L + 1 : ℝ) * m)| ≤
      (1 + Real.log 2) / (L + 1 : ℝ) + Real.log (m + 1 : ℝ) / m := by
  have h := cycle_log_product_bounds hm hB hLo hHi
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hLog : 0 ≤ Real.log (m + 1 : ℝ) := Real.log_nonneg (by have := hmR.le; linarith)
  have hTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← sub_div, abs_div, abs_of_pos (mul_pos hL hmR)]
  apply (div_le_iff₀ (mul_pos hL hmR)).mpr
  have he : ((1 + Real.log 2) / (L + 1 : ℝ) + Real.log (m + 1 : ℝ) / m) *
      ((L + 1 : ℝ) * m) = m * (1 + Real.log 2) + (L + 1) * Real.log (m + 1 : ℝ) := by
    field_simp
    <;> ring
  rw [he]
  apply abs_le.mpr
  constructor <;> nlinarith [h.2.1, h.2.2]

theorem midpoint_cycle_permanent_log_product_error {m : ℕ} [NeZero m]
    (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) (hMono : Antitone a)
    (hRatio : Antitone (fun j => a j / cycleMidpoint j))
    (L : ℕ) (c : Fin (L + 1)) {q : ℝ} (hq : 0 < q) :
    let P := Matrix.permanent (weightedCycleProfile (finRotate (L + 1)) c
      (fun j => (a j / cycleMidpoint j) ^ L) + Matrix.diagonal (fun _ => q))
    let B := ∏ j : Fin m, (a j ^ L + q ^ (L + 1))
    |Real.log P / ((L + 1 : ℝ) * m) - Real.log B / ((L + 1 : ℝ) * m)| ≤
      (1 + Real.log 2) / (L + 1 : ℝ) + Real.log (m + 1 : ℝ) / m := by
  have hb := midpoint_cycle_permanent_product_bounds a ha hMono hRatio L c hq.le
  exact cycle_normalized_log_product_error (Nat.pos_of_ne_zero (NeZero.ne m))
    (Finset.prod_pos (fun j _ => add_pos_of_nonneg_of_pos (pow_nonneg (ha j) L)
      (pow_pos hq _))) hb.1 hb.2

end EllipticLaw.Section5
