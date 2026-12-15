module

public import EllipticLaw.Basic

/-! # Elementary exponential remainder bounds for Bernstein concentration -/

@[expose] public section

noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exp_first_order_remainder_bound (x : ℝ) :
    |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  let S : Set ℝ := Set.Icc (-|x|) |x|
  have h0 : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hx : x ∈ S := ⟨neg_abs_le x, le_abs_self x⟩
  have hExp : ∀ y ∈ S, |Real.exp y - 1| ≤ Real.exp |x| * |y| := by
    intro y hy
    have hder : ∀ s ∈ S, ‖Real.exp s‖ ≤ Real.exp |x| := by
      intro s hs
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hs.2
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt) hder (convex_Icc _ _) h0 hy
    simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using! hh
  have hD : ∀ y ∈ S, HasDerivWithinAt (fun s => Real.exp s - 1 - s) (Real.exp y - 1) S y := by
    intro y _
    simpa only [sub_zero] using! (((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)).hasDerivWithinAt
  have hb : ∀ y ∈ S, ‖Real.exp y - 1‖ ≤ Real.exp |x| * |x| := by
    intro y hy
    have hyabs : |y| ≤ |x| := abs_le.mpr hy
    simpa only [Real.norm_eq_abs] using
      (hExp y hy).trans (mul_le_mul_of_nonneg_left hyabs (Real.exp_nonneg _))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hb (convex_Icc _ _) h0 hx
  have he : Real.exp |x| * |x| * |x| = x ^ 2 * Real.exp |x| := by
    calc Real.exp |x| * |x| * |x| = Real.exp |x| * |x| ^ 2 := by ring
         _ = x ^ 2 * Real.exp |x| := by rw [sq_abs]; ring
  simpa only [Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs, he] using! hh

theorem exponential_local_quadratic_bound {q t : ℝ} (hq : 0 < q) (ht : |t| ≤ q / 2) (x : ℝ) :
    Real.exp (t * x) ≤ 1 + t * x + (8 * t ^ 2 / q ^ 2) * Real.exp (q * |x|) := by
  let y := q / 2 * |x|
  have hy : 0 ≤ y := mul_nonneg (by positivity) (abs_nonneg x)
  have htx : |t * x| ≤ y := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg x)
  have hp := Real.pow_div_factorial_le_exp y hy 2
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hp
  have hxsq : x ^ 2 ≤ (8 / q ^ 2) * Real.exp y := by
    have hs : y ^ 2 = q ^ 2 / 4 * x ^ 2 := by dsimp [y]; nlinarith [sq_abs x]
    rw [hs] at hp
    calc x ^ 2 ≤ (8 * Real.exp y) / q ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hq)).mpr (by nlinarith)
         _ = (8 / q ^ 2) * Real.exp y := by ring
  have hprod : x ^ 2 * Real.exp |t * x| ≤ (8 / q ^ 2) * Real.exp (q * |x|) := by
    calc
      _ ≤ ((8 / q ^ 2) * Real.exp y) * Real.exp y :=
        mul_le_mul hxsq (Real.exp_le_exp.mpr htx) (Real.exp_nonneg _) (by positivity)
      _ = (8 / q ^ 2) * Real.exp (q * |x|) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [y]
        ring
  have hr := (le_abs_self (Real.exp (t * x) - 1 - t * x)).trans
    (exp_first_order_remainder_bound (t * x))
  rw [mul_pow] at hr
  have hh := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
  have hh' : t ^ 2 * x ^ 2 * Real.exp |t * x| ≤
      (8 * t ^ 2 / q ^ 2) * Real.exp (q * |x|) := by
    convert hh using 1 <;> ring
  calc Real.exp (t * x) ≤ 1 + t * x + t ^ 2 * x ^ 2 * Real.exp |t * x| := by linarith
       _ ≤ _ := by simpa only [add_comm] using! add_le_add_left hh' (1 + t * x)

end EllipticLaw
