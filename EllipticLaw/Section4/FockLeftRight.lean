module

public import EllipticLaw.Section4.FockReversal

/-! # Left/right Fock commutators and the vacuum projection -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {α : Type*} [DecidableEq α]

def fockVacuumProjection : WordFockSpace α →L[ℂ] WordFockSpace α :=
  InnerProductSpace.rankOne ℂ fockVacuum fockVacuum

theorem fockVacuumProjection_single (w : List α) (c : ℂ) :
    fockVacuumProjection (lp.single (E := fun _ : List α => ℂ) 2 w c) =
      if w = [] then lp.single 2 [] c else 0 := by
  rw [fockVacuumProjection, InnerProductSpace.rankOne_apply]
  change inner ℂ (fockBasis []) (lp.single 2 w c) • fockVacuum = _
  rw [inner_fockBasis]
  by_cases hw : w = []
  · subst w
    simp only [lp.single_apply_self, if_pos rfl, fockVacuum, fockBasis, ← lp.single_smul]
    simp
  · rw [lp.single_apply_ne (E := fun _ : List α => ℂ) 2 w c (Ne.symm hw)]
    simp [hw]

theorem fockVacuumProjection_adjoint :
    ContinuousLinearMap.adjoint (fockVacuumProjection (α := α)) = fockVacuumProjection := by
  exact InnerProductSpace.adjoint_rankOne _ _

theorem fockRightAnnihilation_single (a b : α) (w : List α) (c : ℂ) :
    ContinuousLinearMap.adjoint (fockRightCreation a)
      (lp.single (E := fun _ : List α => ℂ) 2 (w ++ [b]) c) =
      if a = b then lp.single 2 w c else 0 := by
  rw [fockRightCreation_adjoint]
  simp only [ContinuousLinearMap.comp_apply, fockReversal_single, List.reverse_append,
    List.reverse_singleton, List.singleton_append, fockAnnihilation_single]
  by_cases hab : a = b
  · simp [hab, fockReversal_single]
  · simp [hab]

theorem fockRightAnnihilation_vacuum (a : α) :
    ContinuousLinearMap.adjoint (fockRightCreation a) fockVacuum = 0 := by
  rw [fockRightCreation_adjoint]
  simp only [ContinuousLinearMap.comp_apply, fockReversal_vacuum, fockAnnihilation_vacuum, map_zero]

theorem fockRightAnnihilation_empty (a : α) (c : ℂ) :
    ContinuousLinearMap.adjoint (fockRightCreation a) (lp.single (E := fun _ : List α => ℂ) 2 [] c) = 0 := by
  have hc : lp.single (E := fun _ : List α => ℂ) 2 [] c = c • fockVacuum := by
    rw [fockVacuum, fockBasis, ← lp.single_smul]
    simp
  rw [hc, map_smul, fockRightAnnihilation_vacuum, smul_zero]

theorem fockCreation_rightCreation_commute (a b : α) :
    (fockCreation a).comp (fockRightCreation b) = (fockRightCreation b).comp (fockCreation a) := by
  apply fockOperator_ext_single
  intro w c
  simp only [ContinuousLinearMap.comp_apply, fockCreation_single, fockRightCreation_single,
    List.cons_append]

theorem fockAnnihilation_rightAnnihilation_commute (a b : α) :
    (ContinuousLinearMap.adjoint (fockCreation a)).comp (ContinuousLinearMap.adjoint (fockRightCreation b)) =
      (ContinuousLinearMap.adjoint (fockRightCreation b)).comp (ContinuousLinearMap.adjoint (fockCreation a)) := by
  have h := congrArg ContinuousLinearMap.adjoint (fockCreation_rightCreation_commute a b)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
  exact h.symm

theorem fockAnnihilation_rightCreation_commutator (a b : α) :
    (ContinuousLinearMap.adjoint (fockCreation a)).comp (fockRightCreation b) =
      (fockRightCreation b).comp (ContinuousLinearMap.adjoint (fockCreation a)) +
        if a = b then fockVacuumProjection else 0 := by
  apply fockOperator_ext_single
  intro w c
  cases w with
  | nil =>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      fockRightCreation_single, List.nil_append, fockAnnihilation_single, fockVacuumProjection_single,
      if_pos rfl]
    have hZero : ContinuousLinearMap.adjoint (fockCreation a) (lp.single (E := fun _ : List α => ℂ) 2 [] c) = 0 := by
      ext v
      rw [fockAnnihilation_coordinate]
      simp [lp.single_apply_ne]
    rw [hZero, map_zero, zero_add]
    by_cases hab : a = b <;> simp [hab, fockVacuumProjection_single]
  | cons k w =>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      fockRightCreation_single, List.cons_append, fockAnnihilation_single, fockVacuumProjection_single,
      List.cons_ne_nil, if_false]
    by_cases hak : a = k
    · subst k
      by_cases hab : a = b
      · subst b
        simp [fockRightCreation_single, fockVacuumProjection_single]
      · simp [hab, fockRightCreation_single, fockVacuumProjection_single]
    · by_cases hab : a = b
      · subst b
        simp [hak, fockRightCreation_single, fockVacuumProjection_single]
      · simp [hak, hab, fockRightCreation_single, fockVacuumProjection_single]

theorem fockRightAnnihilation_creation_commutator (a b : α) :
    (ContinuousLinearMap.adjoint (fockRightCreation b)).comp (fockCreation a) =
      (fockCreation a).comp (ContinuousLinearMap.adjoint (fockRightCreation b)) +
        if a = b then fockVacuumProjection else 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (fockAnnihilation_rightCreation_commutator a b)
  rw [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at h
  by_cases hab : a = b <;> simpa [hab, fockVacuumProjection_adjoint] using h

end EllipticLaw.Section4
