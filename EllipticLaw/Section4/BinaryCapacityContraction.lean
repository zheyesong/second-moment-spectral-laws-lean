module

public import EllipticLaw.Section4.BinaryCapacityPositive
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Binary contraction with boundary coefficients and entropy endpoints -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

open Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem binary_capacity_contraction_zero {a b c d L : ℝ}
    (ha : 0 ≤ a)
    (hLower : ∀ y : ℝ, 0 < y → ∀ z : ℝ, 0 < z →
      Real.exp L ≤ a * y * z + b * y + c * z + d) :
    Real.exp L ≤ a + d := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n, 0 < t n := by intro n; dsimp [t]; positivity
  have hlim : Tendsto (fun n => a * t n * t n + b * t n + c * t n + d)
      atTop (nhds d) := by
    convert (((tendsto_const_nhds.mul ht).mul ht).add (tendsto_const_nhds.mul ht)).add
      (tendsto_const_nhds.mul ht) |>.add tendsto_const_nhds using 1 <;> simp
  have hd := ge_of_tendsto hlim (Eventually.of_forall (fun n => hLower _ (hp n) _ (hp n)))
  linarith

theorem binary_capacity_contraction_one {a b c d L : ℝ}
    (hd : 0 ≤ d)
    (hLower : ∀ y : ℝ, 0 < y → ∀ z : ℝ, 0 < z →
      Real.exp (L + Real.log y + Real.log z) ≤ a * y * z + b * y + c * z + d) :
    Real.exp L ≤ a + d := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n, 0 < t n := by intro n; dsimp [t]; positivity
  have hEach (n : ℕ) : Real.exp L ≤ a + b * t n + c * t n + d * (t n) ^ 2 := by
    have hn := hp n
    have h := mul_le_mul_of_nonneg_right
      (hLower (t n)⁻¹ (inv_pos.mpr hn) (t n)⁻¹ (inv_pos.mpr hn)) (sq_nonneg (t n))
    have he : Real.exp (L + Real.log (t n)⁻¹ + Real.log (t n)⁻¹) * (t n)^2 =
        Real.exp L := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (inv_pos.mpr hn)]
      field_simp
    have hr : (a * (t n)⁻¹ * (t n)⁻¹ + b * (t n)⁻¹ + c * (t n)⁻¹ + d) * (t n)^2 =
        a + b * t n + c * t n + d * (t n)^2 := by
      field_simp <;> ring
    rwa [he, hr] at h
  have hlim : Tendsto (fun n => a + b * t n + c * t n + d * (t n)^2)
      atTop (nhds a) := by
    convert ((tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).add
      (tendsto_const_nhds.mul ht)).add (tendsto_const_nhds.mul (ht.pow 2)) using 1 <;> simp
  have ha := ge_of_tendsto hlim (Eventually.of_forall hEach)
  linarith

/-- Diagonal contraction loses at most the binary entropy. The determinant condition
is the only dependence assumption; zero coefficients and q=0,1 are included. -/
theorem binary_capacity_contraction {a b c d q L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdet : b * c ≤ a * d) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hLower : ∀ y : ℝ, 0 < y → ∀ z : ℝ, 0 < z →
      Real.exp (L + q * (Real.log y + Real.log z)) ≤ a * y * z + b * y + c * z + d) :
    Real.exp (L - binaryEntropy q) ≤ a + d := by
  by_cases hqz : q = 0
  · subst q
    simpa [binaryEntropy] using binary_capacity_contraction_zero ha (by simpa using hLower)
  by_cases hqo : q = 1
  · subst q
    simpa [binaryEntropy] using binary_capacity_contraction_one hd
      (by simpa only [one_mul, add_assoc] using hLower)
  have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
  have hql : q < 1 := lt_of_le_of_ne hq1 hqo
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n, 0 < t n := by intro n; dsimp [t]; positivity
  have hEach (n : ℕ) : Real.exp (L - binaryEntropy q) ≤ (a + t n) + (d + t n) := by
    have hn := hp n
    apply positive_binary_capacity_contraction (by linarith) (by linarith) hb hc
      (by nlinarith) hqp hql
    intro y hy z hz
    exact (hLower y hy z hz).trans (by
      have hh := mul_nonneg hn.le (mul_nonneg hy.le hz.le)
      nlinarith)
  have hlim : Tendsto (fun n => (a + t n) + (d + t n)) atTop (nhds (a + d)) := by
    convert (tendsto_const_nhds.add ht).add (tendsto_const_nhds.add ht) using 1 <;> simp
  exact ge_of_tendsto hlim (Eventually.of_forall hEach)

end EllipticLaw.Section4
