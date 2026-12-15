module

public import EllipticLaw.Section4.FockWordOperators
public import Mathlib.Tactic.NoncommRing

/-! # The exact prefix/suffix contraction sum for vacuum moments -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {κ : Type*} [DecidableEq κ]

/-- Moving one right annihilator through a word produces one vacuum contraction
at each matching letter. The vacuum projection splits the remaining word. -/
theorem fockVacuumState_word_contractions (a : κ × Bool) (W : List (κ × Bool))
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockVacuumState (T * ContinuousLinearMap.adjoint (fockRightCreation a) * fockWordOperator W) =
      ∑ k : Fin W.length, if a = W.get k then
        fockVacuumState (T * fockWordOperator (W.take k.val)) *
          fockVacuumState (fockWordOperator (W.drop (k.val + 1))) else 0 := by
  induction W generalizing T with
  | nil =>
    simp only [fockWordOperator_nil, mul_one, List.length_nil, Fin.sum_univ_zero]
    exact fockVacuumState_rightAnnihilation_tail T a
  | cons b W ih =>
    have hExpand : T * ContinuousLinearMap.adjoint (fockRightCreation a) * fockWordOperator (b :: W) =
        (T * fockLetter b) * ContinuousLinearMap.adjoint (fockRightCreation a) * fockWordOperator W +
          T * (if a = b then fockVacuumProjection else 0) * fockWordOperator W := by
      rw [fockWordOperator_cons]
      calc
        _ = T * (ContinuousLinearMap.adjoint (fockRightCreation a) * fockLetter b) * fockWordOperator W := by noncomm_ring
        _ = _ := by rw [fockRightAnnihilation_letter_commutator]; noncomm_ring
    rw [hExpand, map_add, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, List.get_cons_succ', Fin.val_zero, Fin.val_succ,
      List.take_zero, fockWordOperator_nil, mul_one, zero_add, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, fockWordOperator_cons]
    have hSum : (∑ k : Fin W.length, if a = W.get k then
        fockVacuumState ((T * fockLetter b) * fockWordOperator (W.take k.val)) *
          fockVacuumState (fockWordOperator (W.drop (k.val + 1))) else 0) =
        ∑ k : Fin W.length, if a = W.get k then
        fockVacuumState (T * (fockLetter b * fockWordOperator (W.take k.val))) *
          fockVacuumState (fockWordOperator (W.drop (k.val + 1))) else 0 := by
      simp only [mul_assoc]
    rw [hSum]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab, fockVacuumState_vacuum_projection]
      exact add_comm _ _
    · rw [if_neg hab, if_neg hab, mul_zero, zero_mul, map_zero, add_zero, zero_add]

/-- The usual noncrossing prefix/suffix recursion for every concrete Fock star word. -/
theorem fockVacuumState_circular_word_recursion (a : κ × Bool) (W : List (κ × Bool)) :
    fockVacuumState (fockWordOperator (a :: W)) =
      ∑ k : Fin W.length, if flipFockLetter a = W.get k then
        fockVacuumState (fockWordOperator (W.take k.val)) *
          fockVacuumState (fockWordOperator (W.drop (k.val + 1))) else 0 := by
  rw [fockWordOperator_cons, fockVacuumState_head_to_rightAnnihilation]
  simpa only [one_mul] using fockVacuumState_word_contractions (flipFockLetter a) W 1

end EllipticLaw.Section4
