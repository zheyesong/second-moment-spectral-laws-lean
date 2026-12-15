module

public import EllipticLaw.Section4.FiniteMarkedEvents
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen

/-! # Integer high moments suffice for the weighted component estimate -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem pow_excess_le_upper_power_mul_excess {x K : ℝ} (hx : 1 ≤ x)
    (hxK : x ≤ K) (hK : 2 ≤ K) (m : ℕ) : x ^ m - 1 ≤ K ^ m * (x - 1) := by
  have hx0 : 0 ≤ x := by linarith
  have hK0 : 0 ≤ K := hx0.trans hxK
  induction m with
  | zero => simp only [pow_zero, sub_self, one_mul]; linarith
  | succ m ih =>
    calc
      _ = x ^ m * (x - 1) + (x ^ m - 1) := by ring
      _ ≤ K ^ m * (x - 1) + K ^ m * (x - 1) :=
        add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxK m) (by linarith)) ih
      _ ≤ K ^ (m + 1) * (x - 1) := by
        rw [pow_succ]
        nlinarith [mul_nonneg (show 0 ≤ K - 2 by linarith)
          (mul_nonneg (pow_nonneg hK0 m) (show 0 ≤ x - 1 by linarith))]

theorem FiniteLaw.mean_pow_le {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x) (m : ℕ) :
    (∑ x, P.mass x * W x) ^ m ≤ ∑ x, P.mass x * W x ^ m := by
  have hh := (convexOn_pow (𝕜 := ℝ) m).map_sum_le
    (t := Finset.univ) (w := P.mass) (p := W)
    (fun x _ => P.nonneg x) P.total (fun x _ => hW x)
  simpa only [smul_eq_mul] using! hh

theorem FiniteLaw.one_le_mean {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (W : Ω → ℝ) (hW : ∀ x, 1 ≤ W x) : 1 ≤ ∑ x, P.mass x * W x := by
  calc
    1 = ∑ x, P.mass x := P.total.symm
    _ ≤ _ := Finset.sum_le_sum (fun x _ => by nlinarith [P.nonneg x, hW x])

theorem FiniteLaw.log_mean_le_of_power_bound {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (W : Ω → ℝ) (hW : ∀ x, 1 ≤ W x) {m : ℕ} (hm : 0 < m) {Z A : ℝ} (hZ : 0 < Z)
    (hMoment : (∑ x, P.mass x * W x ^ m) ≤ (1 / Z ^ 2) * Real.exp A) :
    Real.log (∑ x, P.mass x * W x) ≤ (-2 * Real.log Z + A) / m := by
  have hMean : 0 < ∑ x, P.mass x * W x := lt_of_lt_of_le zero_lt_one (P.one_le_mean W hW)
  have hp := (P.mean_pow_le W (fun x => by linarith [hW x]) m).trans hMoment
  have hh := Real.log_le_log (pow_pos hMean m) hp
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_div one_ne_zero (pow_ne_zero _ hZ.ne'), Real.log_one, Real.log_pow, Real.log_exp] at hh
  norm_num only [Nat.cast_ofNat] at hh
  apply (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
  nlinarith

end EllipticLaw.Section4
