module

public import EllipticLaw.Section4.FockLeftRight
public import Mathlib.Data.List.Basic

/-! # The exact root/branch decomposition of finite-alphabet word Fock space -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α : Type*} [DecidableEq α]

theorem fockRightAnnihilation_rightCreation (a b : α) :
    (ContinuousLinearMap.adjoint (fockRightCreation a)).comp (fockRightCreation b) =
      if a = b then ContinuousLinearMap.id ℂ (WordFockSpace α) else 0 := by
  apply fockOperator_ext_single
  intro w c
  rw [ContinuousLinearMap.comp_apply, fockRightCreation_single, fockRightAnnihilation_single]
  by_cases hab : a = b <;> simp [hab]

theorem fockVacuumProjection_rightCreation (a : α) :
    (fockVacuumProjection (α := α)).comp (fockRightCreation a) = 0 := by
  apply fockOperator_ext_single
  intro w c
  rw [ContinuousLinearMap.comp_apply, fockRightCreation_single, fockVacuumProjection_single]
  simp

theorem fockRightAnnihilation_vacuumProjection (a : α) :
    (ContinuousLinearMap.adjoint (fockRightCreation a)).comp fockVacuumProjection = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (fockVacuumProjection_rightCreation a)
  simpa only [ContinuousLinearMap.adjoint_comp, fockVacuumProjection_adjoint, map_zero] using h

/-- The vacuum plus all last-letter branches is exactly the whole Hilbert space. -/
theorem fock_right_branch_resolution [Fintype α] :
    fockVacuumProjection + (∑ a : α, (fockRightCreation a).comp (ContinuousLinearMap.adjoint (fockRightCreation a))) =
      ContinuousLinearMap.id ℂ (WordFockSpace α) := by
  apply fockOperator_ext_single
  intro w c
  rcases List.eq_nil_or_concat' w with hw | ⟨v,b,rfl⟩
  · subst w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, fockRightAnnihilation_empty, map_zero,
      Finset.sum_const_zero, fockVacuumProjection_single, if_pos rfl, add_zero,
      ContinuousLinearMap.id_apply]
    simp
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, fockRightAnnihilation_single,
      fockVacuumProjection_single, List.append_eq_nil_iff, List.cons_ne_nil,
      and_false, if_false, zero_add, ContinuousLinearMap.id_apply]
    have hTerm (a : α) : fockRightCreation a (if a = b then lp.single 2 v c else 0) =
        if a = b then lp.single 2 (v ++ [b]) c else 0 := by
      by_cases hab : a = b
      · subst a
        simp [fockRightCreation_single]
      · simp [hab]
    simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Every last-letter branch carries another copy of each left creation operator. -/
theorem fock_right_branch_creation_cavity (a b c : α) :
    (ContinuousLinearMap.adjoint (fockRightCreation a)).comp ((fockCreation b).comp (fockRightCreation c)) =
      if a = c then fockCreation b else 0 := by
  rw [fockCreation_rightCreation_commute, ← ContinuousLinearMap.comp_assoc,
    fockRightAnnihilation_rightCreation]
  by_cases hac : a = c <;> simp [hac]

/-- The same cavity identity holds for left annihilation, including its root term. -/
theorem fock_right_branch_annihilation_cavity (a b c : α) :
    (ContinuousLinearMap.adjoint (fockRightCreation a)).comp
      ((ContinuousLinearMap.adjoint (fockCreation b)).comp (fockRightCreation c)) =
      if a = c then ContinuousLinearMap.adjoint (fockCreation b) else 0 := by
  rw [fockAnnihilation_rightCreation_commutator, ContinuousLinearMap.comp_add,
    ← ContinuousLinearMap.comp_assoc, fockRightAnnihilation_rightCreation]
  have hRoot : (ContinuousLinearMap.adjoint (fockRightCreation a)).comp
      (if b = c then fockVacuumProjection else 0) = 0 := by
    by_cases hbc : b = c <;> simp [hbc, fockRightAnnihilation_vacuumProjection]
  rw [hRoot, add_zero]
  by_cases hac : a = c <;> simp [hac]

end EllipticLaw.Section4
