module

public import EllipticLaw.Section4.FockCircularSeparating

/-! # Star words and the rank-one contraction identity for circular moments -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {κ : Type*} [DecidableEq κ]

def flipFockLetter (a : κ × Bool) : κ × Bool := (a.1, !a.2)

def fockLetter (a : κ × Bool) : CircularFockSpace κ →L[ℂ] CircularFockSpace κ :=
  if a.2 then ContinuousLinearMap.adjoint (fockCircular a.1) else fockCircular a.1

def fockWordOperator (W : List (κ × Bool)) : CircularFockSpace κ →L[ℂ] CircularFockSpace κ :=
  (W.map fockLetter).prod

theorem flipFockLetter_involutive (a : κ × Bool) : flipFockLetter (flipFockLetter a) = a := by
  cases a; simp [flipFockLetter]

theorem fockWordOperator_nil : fockWordOperator ([] : List (κ × Bool)) = 1 := rfl

theorem fockWordOperator_cons (a : κ × Bool) (W : List (κ × Bool)) :
    fockWordOperator (a :: W) = fockLetter a * fockWordOperator W := rfl

theorem fockWordOperator_append (U V : List (κ × Bool)) :
    fockWordOperator (U ++ V) = fockWordOperator U * fockWordOperator V := by
  simp only [fockWordOperator, List.map_append, List.prod_append]

theorem fockLetter_adjoint_vacuum (a : κ × Bool) :
    ContinuousLinearMap.adjoint (fockLetter a) fockVacuum = fockBasis [flipFockLetter a] := by
  rcases a with ⟨k,b⟩
  cases b <;> simp [fockLetter, flipFockLetter, ContinuousLinearMap.adjoint_adjoint,
    fockCircular_vacuum, fockCircular_adjoint_vacuum]

theorem fockVacuumState_vacuum_projection (S T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockVacuumState (S * fockVacuumProjection * T) = fockVacuumState S * fockVacuumState T := by
  simp only [fockVacuumState_inner, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, fockVacuumProjection,
    InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]
  ring

theorem fockVacuumState_rightAnnihilation_tail (S : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (a : κ × Bool) : fockVacuumState (S * ContinuousLinearMap.adjoint (fockRightCreation a)) = 0 := by
  rw [fockVacuumState_inner, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, fockRightAnnihilation_vacuum, map_zero, inner_zero_right]

theorem fockVacuumState_head_to_rightAnnihilation (a : κ × Bool)
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockVacuumState (fockLetter a * T) =
      fockVacuumState (ContinuousLinearMap.adjoint (fockRightCreation (flipFockLetter a)) * T) := by
  change fockVacuumState ((fockLetter a).comp T) = fockVacuumState ((ContinuousLinearMap.adjoint (fockRightCreation (flipFockLetter a))).comp T)
  rw [fockVacuumState_comp_inner, fockVacuumState_comp_inner, fockLetter_adjoint_vacuum,
    ContinuousLinearMap.adjoint_adjoint]
  exact congrArg (fun ξ => inner ℂ ξ (T fockVacuum)) (fockRightCreation_single (flipFockLetter a) [] 1).symm

/-- The vacuum projection is the contraction term. It factorizes the prefix and
suffix expectations, giving the noncrossing Wick recursion. -/
theorem fockRightAnnihilation_letter_commutator (a b : κ × Bool) :
    ContinuousLinearMap.adjoint (fockRightCreation a) * fockLetter b =
      fockLetter b * ContinuousLinearMap.adjoint (fockRightCreation a) +
        if a = b then fockVacuumProjection else 0 := by
  rcases b with ⟨k,b⟩
  cases b with
  | false =>
    have hC := fockRightAnnihilation_creation_commutator (k,false) a
    have hA := fockAnnihilation_rightAnnihilation_commute (k,true) a
    change (ContinuousLinearMap.adjoint (fockRightCreation a)).comp (fockLetter (k,false)) =
      (fockLetter (k,false)).comp (ContinuousLinearMap.adjoint (fockRightCreation a)) + _
    simp only [fockLetter, Bool.false_eq_true, if_false, fockCircular,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    have hIf : (if (k,false) = a then (fockVacuumProjection : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) else 0) =
        if a = (k,false) then fockVacuumProjection else 0 := by
      by_cases h : a = (k,false)
      · subst a; rfl
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [hIf] at hC
    rw [hC, ← hA]
    abel
  | true =>
    have hC := fockRightAnnihilation_creation_commutator (k,true) a
    have hA := fockAnnihilation_rightAnnihilation_commute (k,false) a
    change (ContinuousLinearMap.adjoint (fockRightCreation a)).comp (fockLetter (k,true)) =
      (fockLetter (k,true)).comp (ContinuousLinearMap.adjoint (fockRightCreation a)) + _
    simp only [fockLetter, if_true, fockCircular, map_add, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    have hIf : (if (k,true) = a then (fockVacuumProjection : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) else 0) =
        if a = (k,true) then fockVacuumProjection else 0 := by
      by_cases h : a = (k,true)
      · subst a; rfl
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [hIf] at hC
    rw [hC, ← hA]
    abel

end EllipticLaw.Section4
