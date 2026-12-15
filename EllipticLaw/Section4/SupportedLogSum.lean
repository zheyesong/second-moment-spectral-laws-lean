module

public import EllipticLaw.Section4.NormalizedRelativeEntropy

/-! # The log-sum inequality with vanishing supported coordinates -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [Fintype α]

theorem supported_log_sum_upper (a b : α → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (hs : ∀ j, b j = 0 → a j = 0) {R : ℝ} (hR : 0 < R)
    (hB : (∑ j, b j) ≤ R) :
    (∑ j, a j * Real.log (b j)) - (∑ j, a j * Real.log (a j)) +
      (∑ j, a j) * Real.log (∑ j, a j) ≤ (∑ j, a j) * Real.log R := by
  let r := ∑ j, a j
  have hr : 0 ≤ r := Finset.sum_nonneg (fun j _ => ha j)
  by_cases hz : r = 0
  · have haj (j : α) : a j = 0 := by
      have hh := Finset.single_le_sum (s := Finset.univ) (fun k _ => ha k) (Finset.mem_univ j)
      change a j ≤ r at hh
      exact le_antisymm (by simpa only [hz] using hh) (ha j)
    simp only [haj, zero_mul, Finset.sum_const_zero, sub_self, zero_add, le_refl]
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    let P := normalizedWeightLaw a ha hrp
    have hpos : 0 < weightTotal b := by
      by_contra! hnot
      have hb0 (j : α) : b j = 0 := by
        have hh := Finset.single_le_sum (s := Finset.univ) (fun k _ => hb k) (Finset.mem_univ j)
        change b j ≤ weightTotal b at hh
        exact le_antisymm (hh.trans hnot) (hb j)
      have he : r = 0 := by simp only [r, fun j => hs j (hb0 j), Finset.sum_const_zero]
      exact hz he
    have hsup (j : α) (hj : b j = 0) : P.mass j = 0 := by
      change a j / r = 0
      rw [hs j hj, zero_div]
    have hh := P.entropy_le_log_weightTotal b hb hpos hsup
    have hlog := Real.log_le_log hpos hB
    have hp : r * P.entropy = -(∑ j, a j * Real.log (a j)) + r * Real.log r := by
      change r * (-(∑ j, (a j / r) * Real.log (a j / r))) = _
      rw [mul_neg, Finset.mul_sum]
      have ht (j : α) : r * (a j / r * Real.log (a j / r)) =
          a j * Real.log (a j) - a j * Real.log r := by
        by_cases hj : a j = 0
        · simp only [hj, zero_div, zero_mul, mul_zero, sub_self]
        · rw [Real.log_div hj hz]
          field_simp
          <;> ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      change -((∑ j, a j * Real.log (a j)) - r * Real.log r) = _
      ring
    have hbmean : r * (∑ j, P.mass j * Real.log (b j)) = ∑ j, a j * Real.log (b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change r * (a j / r * Real.log (b j)) = _
      field_simp
    have hmul := mul_le_mul_of_nonneg_left hh hr
    rw [mul_sub, hp, hbmean] at hmul
    have hmul' := mul_le_mul_of_nonneg_left hlog hr
    change (∑ j, a j * Real.log (b j)) - (∑ j, a j * Real.log (a j)) +
      r * Real.log r ≤ r * Real.log R
    change r * Real.log (∑ j, b j) ≤ r * Real.log R at hmul'
    change -(∑ j, a j * Real.log (a j)) + r * Real.log r ≤
      r * Real.log (∑ j, b j) - ∑ j, a j * Real.log (b j) at hmul
    linarith

end EllipticLaw.Section4
