module

public import EllipticLaw.Appendix.CharacteristicShellGap

/-! # Finite exponential averages and a quantitative unit-circle gap -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem unitCircle_power_sub_one_le (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z ^ (n + 1) - 1 = z * (z ^ n - 1) + (z - 1) := by ring
    rw [he]
    calc
      _ ≤ ‖z * (z ^ n - 1)‖ + ‖z - 1‖ := norm_add_le _ _
      _ = ‖z ^ n - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ _ := by push_cast; nlinarith

theorem unitCircle_norm_sub_one_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have hs := Complex.sq_norm z
  have hd := Complex.sq_norm (z - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero] at hs hd
  nlinarith

theorem unitCircle_power_real_gap (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    1 - (z ^ n).re ≤ (n : ℝ) ^ 2 * (1 - z.re) := by
  have hn : ‖z ^ n‖ = 1 := by simp [hz]
  have hb := unitCircle_power_sub_one_le z hz n
  have hp := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [unitCircle_norm_sub_one_sq _ hn, mul_pow, unitCircle_norm_sub_one_sq _ hz] at hp
  nlinarith

def unitCircleAverage (m Q : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j : Fin m, z ^ (j.val * Q)

theorem unitCircleAverage_norm_le {m : ℕ} (hm : 0 < m) (Q : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖unitCircleAverage m Q z‖ ≤ 1 := by
  unfold unitCircleAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ j : Fin m, z ^ (j.val * Q)‖ ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ j : Fin m, ‖z ^ (j.val * Q)‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, hz]
  calc
    _ ≤ (m : ℝ)⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hm.ne')

theorem unitCircleAverage_real_lower {m : ℕ} (hm : 0 < m) (Q : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    1 - (m * Q : ℕ) ^ 2 * (1 - z.re) ≤ (unitCircleAverage m Q z).re := by
  have hg : 0 ≤ 1 - z.re := by
    have hh := Complex.re_le_norm z
    rw [hz] at hh
    linarith
  have hs : (m : ℝ) * (1 - (m * Q : ℕ) ^ 2 * (1 - z.re)) ≤
      ∑ j : Fin m, (z ^ (j.val * Q)).re := by
    calc
      _ = ∑ _j : Fin m, (1 - (m * Q : ℕ) ^ 2 * (1 - z.re)) := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hj : (j.val * Q : ℕ) ≤ m * Q := Nat.mul_le_mul_right Q j.isLt.le
        have hjr : (j.val * Q : ℝ) ≤ (m * Q : ℕ) := by exact_mod_cast hj
        have hsq := pow_le_pow_left₀ (show 0 ≤ (j.val * Q : ℝ) by positivity) hjr 2
        have hh := unitCircle_power_real_gap z hz (j.val * Q)
        push_cast at hh
        nlinarith [mul_le_mul_of_nonneg_right hsq hg]
  have he : (unitCircleAverage m Q z).re = (m : ℝ)⁻¹ *
      ∑ j : Fin m, (z ^ (j.val * Q)).re := by
    simp [unitCircleAverage, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  rw [he]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  exact (le_inv_mul_iff₀ hmR).mpr (by simpa only [mul_comm] using hs)

theorem unitCircleAverage_square_gap {m : ℕ} (hm : 0 < m) (Q : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    1 - ‖unitCircleAverage m Q z‖ ^ 2 ≤
      2 * (m * Q : ℕ) ^ 2 * (1 - z.re) := by
  have hr := unitCircleAverage_real_lower hm Q z hz
  have hn := Complex.re_le_norm (unitCircleAverage m Q z)
  nlinarith [sq_nonneg (‖unitCircleAverage m Q z‖ - 1)]

end EllipticLaw
