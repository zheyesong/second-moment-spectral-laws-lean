module

public import EllipticLaw.Section4.FockCircularOperators
public import EllipticLaw.Section4.FockLeftRight

/-! # Commuting right circular operators and vacuum cyclicity identities -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {κ : Type*} [DecidableEq κ]

theorem fockCircular_right_commute (i j : κ) : Commute (fockCircular i) (fockRightCircular j) := by
  have h1 := fockAnnihilation_rightCreation_commutator (i,true) (j,false)
  have h2 := fockRightAnnihilation_creation_commutator (i,false) (j,true)
  simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false, if_false, add_zero] at h1 h2
  change (fockCircular i).comp (fockRightCircular j) = (fockRightCircular j).comp (fockCircular i)
  simp only [fockCircular, fockRightCircular, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [fockCreation_rightCreation_commute, fockAnnihilation_rightAnnihilation_commute, h1, ← h2]
  abel

theorem fockCircular_right_adjoint_commute (i j : κ) :
    Commute (fockCircular i) (ContinuousLinearMap.adjoint (fockRightCircular j)) := by
  have h1 := fockRightAnnihilation_creation_commutator (i,false) (j,false)
  have h2 := fockAnnihilation_rightCreation_commutator (i,true) (j,true)
  simp only [Prod.mk.injEq, and_true] at h1 h2
  change (fockCircular i).comp (ContinuousLinearMap.adjoint (fockRightCircular j)) =
    (ContinuousLinearMap.adjoint (fockRightCircular j)).comp (fockCircular i)
  simp only [fockCircular, fockRightCircular, map_add, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [h1, h2, fockCreation_rightCreation_commute, fockAnnihilation_rightAnnihilation_commute]
  abel

theorem fockRightCircular_vacuum (k : κ) :
    fockRightCircular k fockVacuum = fockCircular k fockVacuum := by
  rw [fockCircular_vacuum]
  simp only [fockRightCircular, ContinuousLinearMap.add_apply, fockRightAnnihilation_vacuum, add_zero]
  exact fockRightCreation_single (k,false) [] 1

theorem fockRightCircular_adjoint_vacuum (k : κ) :
    ContinuousLinearMap.adjoint (fockRightCircular k) fockVacuum =
      ContinuousLinearMap.adjoint (fockCircular k) fockVacuum := by
  rw [fockCircular_adjoint_vacuum]
  simp only [fockRightCircular, map_add, ContinuousLinearMap.add_apply, fockRightAnnihilation_vacuum,
    ContinuousLinearMap.adjoint_adjoint, zero_add]
  exact fockRightCreation_single (k,true) [] 1

/-- A commuting right realization with the same vacuum and adjoint-vacuum vectors
moves one generator around the vacuum expectation. -/
theorem fockVacuumState_cyclic_of_right {α : Type*} [DecidableEq α]
    (T g r : WordFockSpace α →L[ℂ] WordFockSpace α) (hTr : Commute T r)
    (hVac : r fockVacuum = g fockVacuum)
    (hVacStar : ContinuousLinearMap.adjoint r fockVacuum = ContinuousLinearMap.adjoint g fockVacuum) :
    fockVacuumState (T.comp g) = fockVacuumState (g.comp T) := by
  rw [fockVacuumState_inner, fockVacuumState_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← hVac]
  have hComm : T (r fockVacuum) = r (T fockVacuum) :=
    congrArg (fun A : WordFockSpace α →L[ℂ] WordFockSpace α => A fockVacuum) hTr.eq
  rw [hComm, ← ContinuousLinearMap.adjoint_inner_left, hVacStar,
    ContinuousLinearMap.adjoint_inner_left]

end EllipticLaw.Section4
