module

public import EllipticLaw.Section4.FockWickContractions

/-! # The full joint circular Wick moment law

The natural-number recursion counts noncrossing pairings: pair the first letter
with an opposite-star copy of the same index, then pair the intervening and
remaining subwords independently. Its value is defined without reference to any
operator. The concrete Fock moments are proved equal to these values.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {κ : Type*} [DecidableEq κ]

def circularWickCount : List (κ × Bool) → ℕ
  | [] => 1
  | a :: W => ∑ k : Fin W.length, if flipFockLetter a = W.get k then
      circularWickCount (W.take k.val) * circularWickCount (W.drop (k.val + 1)) else 0
termination_by W => W.length
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem circularWickCount_nil : circularWickCount ([] : List (κ × Bool)) = 1 := by
  rw [circularWickCount]

theorem circularWickCount_cons (a : κ × Bool) (W : List (κ × Bool)) :
    circularWickCount (a :: W) = ∑ k : Fin W.length, if flipFockLetter a = W.get k then
      circularWickCount (W.take k.val) * circularWickCount (W.drop (k.val + 1)) else 0 := by
  rw [circularWickCount]

/-- Every joint star moment agrees with the independent circular Wick recursion. -/
theorem fockCircular_joint_wick_moments (W : List (κ × Bool)) :
    fockVacuumState (fockWordOperator W) = (circularWickCount W : ℂ) := by
  have hAll : ∀ n : ℕ, ∀ W : List (κ × Bool), W.length = n →
      fockVacuumState (fockWordOperator W) = (circularWickCount W : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hLen
      cases W with
      | nil => rw [fockWordOperator_nil, fockVacuumState_one, circularWickCount_nil]; norm_num
      | cons a W =>
        rw [fockVacuumState_circular_word_recursion, circularWickCount_cons]
        push_cast
        apply Finset.sum_congr rfl
        intro k _
        by_cases hMatch : flipFockLetter a = W.get k
        · rw [if_pos hMatch, if_pos hMatch]
          have hTake : (W.take k.val).length < n := by simp only [List.length_cons] at hLen; simp only [List.length_take]; omega
          have hDrop : (W.drop (k.val + 1)).length < n := by simp only [List.length_cons] at hLen; simp only [List.length_drop]; omega
          rw [ih _ hTake _ rfl, ih _ hDrop _ rfl]
        · rw [if_neg hMatch, if_neg hMatch]
  exact hAll W.length W rfl

theorem fockCircular_joint_moment_im_zero (W : List (κ × Bool)) :
    (fockVacuumState (fockWordOperator W)).im = 0 := by
  rw [fockCircular_joint_wick_moments]
  simp

theorem fockCircular_joint_moment_re_nonneg (W : List (κ × Bool)) :
    0 ≤ (fockVacuumState (fockWordOperator W)).re := by
  rw [fockCircular_joint_wick_moments]
  simp

end EllipticLaw.Section4
