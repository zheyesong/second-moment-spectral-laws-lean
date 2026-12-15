module

public import EllipticLaw.Section4.RandomRevealRecord

/-! # The at-most-one-bit information cost of each reveal, as in (4.29) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

theorem revealStep_information_identity (P : FiniteLaw α) (bits : ι → α → Bool) :
    P.entropy - revealStepAverage P bits (fun Q => Q.entropy) =
      (Fintype.card ι : ℝ)⁻¹ * coordinateEntropySum P bits := by
  have hconst : P.entropy = (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, P.entropy := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  conv_lhs => lhs; rw [hconst]
  rw [revealStepAverage_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change P.entropy - P.conditionalEntropy (bits i) = (P.map (bits i)).entropy
  linarith [P.entropy_chain_rule (bits i)]

theorem revealStep_information_cost (P : FiniteLaw α) (bits : ι → α → Bool) :
    P.entropy - revealStepAverage P bits (fun Q => Q.entropy) ≤ Real.log 2 := by
  rw [revealStep_information_identity]
  have hh := mul_le_mul_of_nonneg_left (coordinateEntropySum_le P bits)
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul] at hh
  exact hh

theorem revealHistory_information_cost (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) :
    P.entropy - revealHistoryAverage P bits n (fun Q => Q.entropy) ≤ n * Real.log 2 := by
  induction n generalizing P with
  | zero => simp only [revealHistoryAverage_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
      have hi := revealStepAverage_mono P bits
        (fun Q => Q.entropy - revealHistoryAverage Q bits n (fun R => R.entropy))
        (fun _ => n * Real.log 2) (fun Q => ih Q)
      rw [revealStepAverage_const, revealStepAverage_sub] at hi
      have hs := revealStep_information_cost P bits
      rw [revealHistoryAverage_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

theorem randomReveal_information_cost (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) :
    P.entropy - randomRevealAverage P bits m hm (fun Q => Q.entropy) ≤ m * Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk (k : ℕ) (hkm : k ∈ Finset.range m) :
      P.entropy - revealHistoryAverage P bits k (fun Q => Q.entropy) ≤ m * Real.log 2 := by
    have hk' : (k : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_range.mp hkm).le
    exact (revealHistory_information_cost P bits k).trans (mul_le_mul_of_nonneg_right hk' hlog)
  have hs := Finset.sum_le_sum (s := Finset.range m) hk
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [randomRevealAverage_eq]
  have hh := div_le_div_of_nonneg_right hs hm'.le
  have hmul (x : ℝ) : ((m : ℝ) * x) / m = x := mul_div_cancel_left₀ _ hm'.ne'
  simpa only [sub_div, hmul] using! hh

end EllipticLaw.Section4
