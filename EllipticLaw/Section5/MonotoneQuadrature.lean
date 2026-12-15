module

public import EllipticLaw.Section5.QuantileRadiusLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # a mesh-size error for monotone quadrature, for the quantile integral. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem monotone_interval_quadrature_error (f : ℝ → ℝ) (hf : Monotone f)
    {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) :
    |(b - a) * f x - ∫ r in a..b, f r| ≤ (b - a) * (f b - f a) := by
  have hp (r : ℝ) (hr : r ∈ Ι a b) : ‖f r - f x‖ ≤ f b - f a := by
    rw [uIoc_of_le hab] at hr
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := hf hr.1.le
    have h₂ := hf hr.2
    have h₃ := hf hx.1
    have h₄ := hf hx.2
    constructor <;> linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hp
  rw [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  simpa only [abs_sub_comm, mul_comm] using hh

theorem monotone_partition_quadrature_error (f : ℝ → ℝ) (hf : Monotone f)
    (a x : ℕ → ℝ) (m : ℕ) (ha : ∀ j < m, a j ≤ a (j + 1))
    (hx : ∀ j < m, x j ∈ Icc (a j) (a (j + 1))) {δ : ℝ}
    (hMesh : ∀ j < m, a (j + 1) - a j ≤ δ) :
    |(∑ j ∈ Finset.range m, (a (j + 1) - a j) * f (x j)) - ∫ r in a 0..a m, f r| ≤
      δ * (f (a m) - f (a 0)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable),
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hi (j : ℕ) (hj : j ∈ Finset.range m) :
      |(a (j + 1) - a j) * f (x j) - ∫ r in a j..a (j + 1), f r| ≤
        δ * (f (a (j + 1)) - f (a j)) := by
    have hj' := Finset.mem_range.mp hj
    exact (monotone_interval_quadrature_error f hf (ha j hj') (hx j hj')).trans
      (mul_le_mul_of_nonneg_right (hMesh j hj') (sub_nonneg.mpr (hf (ha j hj'))))
  calc
    _ ≤ ∑ j ∈ Finset.range m, δ * (f (a (j + 1)) - f (a j)) := Finset.sum_le_sum hi
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun r => δ * r) (Finset.sum_range_sub (fun j => f (a j)) m)

theorem monotone_midpoint_quadrature_error (f : ℝ → ℝ) (hf : Monotone f)
    {m : ℕ} (hm : 0 < m) :
    |((∑ j ∈ Finset.range m, f (((j : ℝ) + 1 / 2) / m)) / m) - ∫ r in (0 : ℝ)..1, f r| ≤
      (f 1 - f 0) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let a := fun j : ℕ => (j : ℝ) / m
  let x := fun j : ℕ => ((j : ℝ) + 1 / 2) / m
  have ha (j : ℕ) (_ : j < m) : a j ≤ a (j + 1) := by
    dsimp [a]
    apply div_le_div_of_nonneg_right _ hmR.le
    push_cast
    linarith
  have hx (j : ℕ) (_ : j < m) : x j ∈ Icc (a j) (a (j + 1)) := by
    dsimp [a, x]
    constructor <;> apply div_le_div_of_nonneg_right _ hmR.le <;> push_cast <;> linarith
  have hs (j : ℕ) : a (j + 1) - a j = 1 / m := by dsimp [a]; push_cast; ring
  have hh := monotone_partition_quadrature_error f hf a x m ha hx (δ := 1 / (m : ℝ))
    (fun j _ => (hs j).le)
  simp_rw [hs] at hh
  have he : (∑ j ∈ Finset.range m, (1 / (m : ℝ)) * f (x j)) =
      (∑ j ∈ Finset.range m, f (x j)) / m := by rw [← Finset.mul_sum]; ring
  rw [he] at hh
  have ha0 : a 0 = 0 := by simp only [a, Nat.cast_zero, zero_div]
  have ham : a m = 1 := div_self hmR.ne'
  rw [ha0, ham] at hh
  simpa only [x, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh

end EllipticLaw.Section5
