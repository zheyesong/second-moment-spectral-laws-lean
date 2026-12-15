module

public import EllipticLaw.Section5.CyclePressureClipping
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # a telescoping proof of the uniform midpoint/falling-factorial error. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def midpointEndpointRatio (r : ℕ) : ℝ := ((r : ℝ) + 1) / (r + 1 / 2)

theorem midpointEndpointRatio_bounds (r : ℕ) :
    1 ≤ midpointEndpointRatio r ∧ midpointEndpointRatio r ≤ ((r : ℝ) + 2) / (r + 1) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hd : (0 : ℝ) < r + 1 / 2 := by linarith
  have he : (0 : ℝ) < r + 1 := by linarith
  constructor
  · exact (le_div_iff₀ hd).mpr (by linarith)
  · apply (div_le_div_iff₀ hd he).mpr
    nlinarith

theorem telescoping_successive_ratio_product (m : ℕ) :
    (∏ r ∈ Finset.range m, (((r : ℝ) + 2) / (r + 1))) = m + 1 := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Finset.prod_range_succ, hm]
    push_cast
    field_simp
    <;> ring

theorem midpointEndpointRatio_product_bound (m : ℕ) :
    (∏ r ∈ Finset.range m, midpointEndpointRatio r) ≤ m + 1 := by
  rw [← telescoping_successive_ratio_product m]
  apply Finset.prod_le_prod₀
  · intro r _
    exact (midpointEndpointRatio_bounds r).1.trans' zero_le_one
  · intro r _
    exact (midpointEndpointRatio_bounds r).2

theorem midpointEndpointRatio_subproduct_bound (m : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range m) :
    1 ≤ (∏ r ∈ A, midpointEndpointRatio r) ∧ (∏ r ∈ A, midpointEndpointRatio r) ≤ m + 1 := by
  refine ⟨Finset.one_le_prod₀ (fun r _ => (midpointEndpointRatio_bounds r).1), ?_⟩
  exact (Finset.prod_le_prod_of_subset_of_one_le₀ hA
    (fun r _ => (midpointEndpointRatio_bounds r).1.trans' zero_le_one)
    (fun r _ _ => (midpointEndpointRatio_bounds r).1)).trans (midpointEndpointRatio_product_bound m)

theorem midpoint_log_sum_error (m : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range m) :
    0 ≤ (∑ r ∈ A, (Real.log ((r : ℝ) + 1) - Real.log (r + 1 / 2))) ∧
      (∑ r ∈ A, (Real.log ((r : ℝ) + 1) - Real.log (r + 1 / 2))) ≤ Real.log (m + 1) := by
  have hr (r : ℕ) : 0 < midpointEndpointRatio r :=
    lt_of_lt_of_le zero_lt_one (midpointEndpointRatio_bounds r).1
  have he : (∑ r ∈ A, (Real.log ((r : ℝ) + 1) - Real.log (r + 1 / 2))) =
      Real.log (∏ r ∈ A, midpointEndpointRatio r) := by
    rw [Real.log_prod (fun r _ => (hr r).ne')]
    apply Finset.sum_congr rfl
    intro r _
    unfold midpointEndpointRatio
    rw [Real.log_div (by positivity) (by positivity)]
  rw [he]
  have hb := midpointEndpointRatio_subproduct_bound m A hA
  exact ⟨Real.log_nonneg hb.1, Real.log_le_log (Finset.prod_pos (fun r _ => hr r)) hb.2⟩

def fallingEndpointProduct (m k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ) / m

def fallingMidpointProduct (m k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) - 1 / 2) / m

theorem falling_midpoint_ratio_bound {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    1 ≤ fallingEndpointProduct m k / fallingMidpointProduct m k ∧
      fallingEndpointProduct m k / fallingMidpointProduct m k ≤ m + 1 := by
  let A := (Finset.range k).image (fun j => m - j - 1)
  have hA : A ⊆ Finset.range m := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hInj : Set.InjOn (fun j => m - j - 1) (Finset.range k) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    change m - i - 1 = m - j - 1 at he
    omega
  have hProd : (∏ r ∈ A, midpointEndpointRatio r) =
      ∏ j ∈ Finset.range k, midpointEndpointRatio (m - j - 1) := Finset.prod_image hInj
  have hRatio : fallingEndpointProduct m k / fallingMidpointProduct m k =
      ∏ j ∈ Finset.range k, midpointEndpointRatio (m - j - 1) := by
    rw [fallingEndpointProduct, fallingMidpointProduct, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hN : m - j = (m - j - 1) + 1 := by omega
    have hCast : ((m - j : ℕ) : ℝ) = ((m - j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hN
    unfold midpointEndpointRatio
    rw [hCast]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hD : (1 + ((m - j - 1 : ℕ) : ℝ) * 2) ≠ 0 := by positivity
    field_simp [hm0, hD]
    <;> ring_nf
    <;> field_simp [hD]
    <;> ring
  rw [hRatio, ← hProd]
  exact midpointEndpointRatio_subproduct_bound m A hA

theorem fallingMidpointProduct_pos {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    0 < fallingMidpointProduct m k := by
  unfold fallingMidpointProduct
  apply Finset.prod_pos
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hN : 1 ≤ m - j := by omega
  have hR : (1 : ℝ) ≤ ((m - j : ℕ) : ℝ) := by exact_mod_cast hN
  exact div_pos (by linarith) (by exact_mod_cast hm)

theorem falling_endpoint_midpoint_product_bounds {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    fallingMidpointProduct m k ≤ fallingEndpointProduct m k ∧
      fallingEndpointProduct m k ≤ (m + 1 : ℝ) * fallingMidpointProduct m k := by
  have hp := fallingMidpointProduct_pos hm hk
  have hb := falling_midpoint_ratio_bound hm hk
  constructor
  · simpa only [one_mul] using (le_div_iff₀ hp).mp hb.1
  · exact (div_le_iff₀ hp).mp hb.2

theorem falling_endpoint_midpoint_log_bounds {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    0 ≤ Real.log (fallingEndpointProduct m k) - Real.log (fallingMidpointProduct m k) ∧
      Real.log (fallingEndpointProduct m k) - Real.log (fallingMidpointProduct m k) ≤ Real.log (m + 1 : ℝ) := by
  have hb := falling_midpoint_ratio_bound hm hk
  have hp := fallingMidpointProduct_pos hm hk
  have he := falling_endpoint_midpoint_product_bounds hm hk
  have hE : 0 < fallingEndpointProduct m k := hp.trans_le he.1
  rw [← Real.log_div hE.ne' hp.ne']
  exact ⟨Real.log_nonneg hb.1, Real.log_le_log (div_pos hE hp) hb.2⟩

end EllipticLaw.Section5
