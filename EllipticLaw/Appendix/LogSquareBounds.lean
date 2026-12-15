module

public import EllipticLaw.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-! # Logarithmic square bounds controlled by first moments -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem log_one_add_square_le_four_mul {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ^ 2 ≤ 4 * t := by
  have hpos : 0 < 1 + t := by linarith
  have hs : 1 ≤ Real.sqrt (1 + t) := by
    simpa only [Real.sqrt_one] using! Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t by linarith)
  have hl : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hlog : Real.log (1 + t) ≤ 2 * (Real.sqrt (1 + t) - 1) := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    rw [Real.log_sqrt hpos.le] at hh
    linarith
  have hsq := (sq_le_sq₀ hl (show 0 ≤ 2 * (Real.sqrt (1 + t) - 1) by linarith)).mpr hlog
  have hr : (Real.sqrt (1 + t) - 1) ^ 2 ≤ t := by
    nlinarith [Real.sq_sqrt hpos.le]
  nlinarith

theorem log_one_add_sum_square_le {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, Real.log (1 + t i)) ^ 2 ≤ 4 * Fintype.card ι * ∑ i, t i := by
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.log (1 + t i))
  simp only [Finset.card_univ] at hh
  have hs : (∑ i, Real.log (1 + t i) ^ 2) ≤ 4 * ∑ i, t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => log_one_add_square_le_four_mul (ht i))
  exact hh.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq (by ring))

theorem mean_half_log_one_add_square_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ((∑ i, Real.log (1 + t i)) / (2 * Fintype.card ι)) ^ 2 ≤
      (∑ i, t i) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos (mul_pos (by norm_num) hn)) hn).mpr
  exact (mul_le_mul_of_nonneg_right (log_one_add_sum_square_le t ht) hn.le).trans_eq (by ring)

end EllipticLaw
