module

public import EllipticLaw.Section4.FockVacuumState
public import EllipticLaw.Section4.FockReversal

/-! # Concrete circular operators and their vacuum second moments

We use the standard full-Fock realization l(k,false) + l(k,true)*. Freeness,
traciality on the generated algebra, and the Brown/Dyson identity are separate
proofs; none is imposed by a structure field here.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {κ : Type*} [DecidableEq κ]

abbrev CircularFockSpace (κ : Type*) := WordFockSpace (κ × Bool)

def fockCircular (k : κ) : CircularFockSpace κ →L[ℂ] CircularFockSpace κ :=
  fockCreation (k, false) + ContinuousLinearMap.adjoint (fockCreation (k, true))

def fockRightCircular (k : κ) : CircularFockSpace κ →L[ℂ] CircularFockSpace κ :=
  fockRightCreation (k, false) + ContinuousLinearMap.adjoint (fockRightCreation (k, true))

theorem fockBasis_inner {α : Type*} [DecidableEq α] (u v : List α) :
    inner ℂ (fockBasis u) (fockBasis v) = if u = v then 1 else 0 := by
  rw [inner_fockBasis]
  simp [fockBasis, lp.single_apply, Pi.single_apply, eq_comm]

theorem fockCircular_vacuum (k : κ) :
    fockCircular k fockVacuum = fockBasis [(k, false)] := by
  simp only [fockCircular, ContinuousLinearMap.add_apply, fockAnnihilation_vacuum, add_zero]
  exact fockCreation_basis (k, false) []

theorem fockCircular_adjoint_vacuum (k : κ) :
    ContinuousLinearMap.adjoint (fockCircular k) fockVacuum = fockBasis [(k, true)] := by
  rw [fockCircular, map_add, ContinuousLinearMap.add_apply,
    fockAnnihilation_vacuum, ContinuousLinearMap.adjoint_adjoint, zero_add]
  exact fockCreation_basis (k, true) []

theorem fockCircular_centered (k : κ) : fockVacuumState (fockCircular k) = 0 := by
  rw [fockCircular, map_add, fockCreation_vacuum_expectation,
    fockAnnihilation_vacuum_expectation, add_zero]

theorem fockCircular_adjoint_centered (k : κ) :
    fockVacuumState (ContinuousLinearMap.adjoint (fockCircular k)) = 0 := by
  rw [fockVacuumState_adjoint, fockCircular_centered, star_zero]

theorem fockVacuumState_comp_inner {α : Type*} [DecidableEq α]
    (S T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockVacuumState (S.comp T) = inner ℂ (ContinuousLinearMap.adjoint S fockVacuum) (T fockVacuum) := by
  rw [fockVacuumState_inner, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem fockCircular_adjoint_covariance (i j : κ) :
    fockVacuumState ((ContinuousLinearMap.adjoint (fockCircular i)).comp (fockCircular j)) =
      if i = j then 1 else 0 := by
  rw [fockVacuumState_comp_inner, ContinuousLinearMap.adjoint_adjoint,
    fockCircular_vacuum, fockCircular_vacuum, fockBasis_inner]
  simp

theorem fockCircular_covariance_adjoint (i j : κ) :
    fockVacuumState ((fockCircular i).comp (ContinuousLinearMap.adjoint (fockCircular j))) =
      if i = j then 1 else 0 := by
  rw [fockVacuumState_comp_inner, fockCircular_adjoint_vacuum,
    fockCircular_adjoint_vacuum, fockBasis_inner]
  simp

theorem fockCircular_covariance (i j : κ) :
    fockVacuumState ((fockCircular i).comp (fockCircular j)) = 0 := by
  rw [fockVacuumState_comp_inner, fockCircular_adjoint_vacuum,
    fockCircular_vacuum, fockBasis_inner]
  simp

theorem fockCircular_norm_le_two (k : κ) : ‖fockCircular k‖ ≤ 2 := by
  unfold fockCircular
  calc
    _ ≤ ‖fockCreation (k, false)‖ + ‖ContinuousLinearMap.adjoint (fockCreation (k, true))‖ := norm_add_le _ _
    _ = 2 := by rw [LinearIsometryEquiv.norm_map, fockCreation_norm, fockCreation_norm]; norm_num

end EllipticLaw.Section4
