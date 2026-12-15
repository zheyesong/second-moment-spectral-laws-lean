module

public import EllipticLaw.Section5.MidpointProductBounds

/-! # Logarithmic largest-summand bounds, allowing zero summands -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem log_sum_largest_term_bounds {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (k : I) (hk : 0 < w k)
    (hMax : ∀ i, w i ≤ w k) :
    0 ≤ Real.log (∑ i, w i) - Real.log (w k) ∧
      Real.log (∑ i, w i) - Real.log (w k) ≤ Real.log (Fintype.card I) := by
  have hLower : w k ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ k)
  have hUpper : (∑ i, w i) ≤ (Fintype.card I : ℝ) * w k := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hMax i)
  have hTotal : 0 < ∑ i, w i := hk.trans_le hLower
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hlogLower := Real.log_le_log hk hLower
  have hlogUpper := Real.log_le_log hTotal hUpper
  rw [Real.log_mul hN.ne' hk.ne'] at hlogUpper
  constructor <;> linarith

theorem normalized_log_sum_largest_term_error {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (k : I) (hk : 0 < w k)
    (hMax : ∀ i, w i ≤ w k) {N : ℝ} (hN : 0 < N) :
    |Real.log (∑ i, w i) / N - Real.log (w k) / N| ≤ Real.log (Fintype.card I) / N := by
  have hh := log_sum_largest_term_bounds w hw k hk hMax
  rw [← sub_div, abs_of_nonneg (div_nonneg hh.1 hN.le)]
  exact div_le_div_of_nonneg_right hh.2 hN.le

end EllipticLaw.Section5
