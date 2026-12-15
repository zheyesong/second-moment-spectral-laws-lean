module

public import EllipticLaw.Section4.ZeroHeightVariationalOptimizer
public import EllipticLaw.Appendix.PermanentEntropy

/-! # The scalar diagonal merge in the supported permanent comparison -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem supported_weight_log_ratio (a p : ℝ) (hs : a = 0 → p = 0) :
    p * Real.log (a / p) = p * Real.log a - p * Real.log p := by
  by_cases hp : p = 0
  · simp only [hp, zero_mul, sub_self]
  · have ha : a ≠ 0 := fun ha => hp (hs ha)
    rw [Real.log_div ha hp]
    ring

theorem diagonal_logsum_merge {s q x m : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hSupp : s = 0 → x = 0) :
    x * Real.log (s / x) + m * Real.log (q / m) ≤ (x + m) * Real.log ((s + q) / (x + m)) := by
  let a := fun b : Bool => if b then x else m
  let b := fun b : Bool => if b then s else q
  have ha (v : Bool) : 0 ≤ a v := by cases v <;> assumption
  have hb (v : Bool) : 0 ≤ b v := by cases v <;> first | exact hq.le | exact hs
  have hSup (v : Bool) (hv : b v = 0) : a v = 0 := by
    cases v with
    | false => exact ((ne_of_gt hq) hv).elim
    | true => exact hSupp hv
  have hB : (∑ v : Bool, b v) ≤ s + q := by simp only [Fintype.sum_bool, b, Bool.false_eq_true, ite_false, ite_true]; linarith
  have hh := supported_log_sum_upper a b ha hb hSup (add_pos_of_nonneg_of_pos hs hq) hB
  simp only [a, b, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true] at hh
  rw [supported_weight_log_ratio s x hSupp,
    supported_weight_log_ratio q m (fun h => ((ne_of_gt hq) h).elim),
    supported_weight_log_ratio (s + q) (x + m) (fun h => ((ne_of_gt (add_pos_of_nonneg_of_pos hs hq)) h).elim)]
  linarith

theorem entropy_diagonal_merge_lower {r x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r ≤ 1) :
    r * Real.log r - x ≤ (r - x) * Real.log (r - x) := by
  have hr0 : 0 ≤ r := hx.trans hxr
  by_cases hz : r = 0
  · have hx0 : x = 0 := le_antisymm (by linarith) hx
    simp only [hz, hx0, zero_mul, sub_self]
    exact le_rfl
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hz)
    have hh := entropyGap_nonneg (sub_nonneg.mpr hxr) hrp
    rw [entropyGap_log_identity hrp] at hh
    have hLog := Real.log_nonpos hr0 hr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hLog]

theorem permanentEntropyEntry_diagonal_lower {s q x r : ℝ}
    (hs : 0 ≤ s) (hq : 0 < q) (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r ≤ 1) (hSupp : s = 0 → x = 0) :
    x * Real.log (s / x) + (1 - r) * Real.log (q / (1 - r)) + r * Real.log r - x ≤
      permanentEntropyEntry (s + q) (x + (1 - r)) := by
  have hMerge := diagonal_logsum_merge hs hq hx (sub_nonneg.mpr hr) hSupp
  have hDiag := entropy_diagonal_merge_lower hx hxr hr
  unfold permanentEntropyEntry
  rw [show 1 - (x + (1 - r)) = r - x by ring]
  linarith

theorem permanentEntropyEntry_offDiagonal_lower {s x : ℝ} (hx : x ≤ 1) :
    x * Real.log (s / x) - x ≤ permanentEntropyEntry s x := by
  unfold permanentEntropyEntry
  linarith [one_sub_mul_log_lower x hx]

end EllipticLaw.Section4
