module

public import EllipticLaw.Abstract.FockColorLocal
public import EllipticLaw.Section4.FockLeftRight

/-! # Centering removes the empty monochromatic word -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {κ : Type*} [DecidableEq κ]

def fockNonemptyColorSpace (i : κ) : Submodule ℂ (CircularFockSpace κ) :=
  Submodule.span ℂ {ξ | ∃ w, ColorWord i w ∧ w ≠ [] ∧ ξ = fockBasis w}

def fockHeadColorSpace (i : κ) : Submodule ℂ (CircularFockSpace κ) :=
  Submodule.span ℂ {ξ | ∃ a w, a.1 = i ∧ ξ = fockBasis (a :: w)}

def fockRemoveVacuum : CircularFockSpace κ →L[ℂ] CircularFockSpace κ :=
  1 - fockVacuumProjection

theorem fockRemoveVacuum_apply (ξ : CircularFockSpace κ) :
    fockRemoveVacuum ξ = ξ - ξ [] • fockVacuum := by
  change ξ - fockVacuumProjection ξ = _
  rw [fockVacuumProjection, InnerProductSpace.rankOne_apply]
  change ξ - inner ℂ (fockBasis []) ξ • fockVacuum = _
  rw [inner_fockBasis]

theorem fockRemoveVacuum_colorWordSpace (i : κ) (ξ : CircularFockSpace κ)
    (hξ : ξ ∈ fockColorWordSpace i) : fockRemoveVacuum ξ ∈ fockNonemptyColorSpace i := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [fockRemoveVacuum_apply]
    by_cases hnil : w = []
    · subst w
      simp only [fockBasis, lp.single_apply_self, one_smul, fockVacuum, sub_self]
      exact (fockNonemptyColorSpace i).zero_mem
    · have hzero : fockBasis w [] = 0 := by
        simp [fockBasis, lp.single_apply_ne, Ne.symm hnil]
      rw [hzero, zero_smul, sub_zero]
      exact Submodule.subset_span ⟨w, hw, hnil, rfl⟩
  | zero => simpa using (fockNonemptyColorSpace i).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using (fockNonemptyColorSpace i).add_mem ihx ihy
  | smul t x hx ih => simpa only [map_smul] using (fockNonemptyColorSpace i).smul_mem t ih

theorem centered_fockColorLocal_vacuum (i : κ)
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (hT : FockColorLocal i T) (hZero : fockVacuumState T = 0) :
    T fockVacuum ∈ fockNonemptyColorSpace i := by
  have h := fockRemoveVacuum_colorWordSpace i _ (hT.1 _ (fockVacuum_mem_colorWordSpace i))
  rw [fockRemoveVacuum_apply, ← fockVacuumState_coordinate, hZero, zero_smul, sub_zero] at h
  exact h

theorem fockNonemptyColorSpace_le_head (i : κ) :
    fockNonemptyColorSpace i ≤ fockHeadColorSpace i := by
  apply Submodule.span_le.mpr
  rintro ξ ⟨w, hw, hnil, rfl⟩
  cases w with
  | nil => exact (hnil rfl).elim
  | cons a w => exact Submodule.subset_span ⟨a, w, hw a (by simp), rfl⟩

theorem fockWordSuffix_nonemptyColorSpace (i : κ) (w : List (κ × Bool))
    (ξ : CircularFockSpace κ) (hξ : ξ ∈ fockNonemptyColorSpace i) :
    fockWordSuffix w ξ ∈ fockHeadColorSpace i := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, hnil, rfl⟩ := hx
    rw [fockWordSuffix_basis]
    cases v with
    | nil => exact (hnil rfl).elim
    | cons a v => exact Submodule.subset_span ⟨a, v ++ w, hv a (by simp), rfl⟩
  | zero => simpa using (fockHeadColorSpace i).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using (fockHeadColorSpace i).add_mem ihx ihy
  | smul t x hx ih => simpa only [map_smul] using (fockHeadColorSpace i).smul_mem t ih

theorem centered_fockColorLocal_changes_head (i j : κ) (hij : i ≠ j)
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (hT : FockColorLocal i T) (hZero : fockVacuumState T = 0)
    (ξ : CircularFockSpace κ) (hξ : ξ ∈ fockHeadColorSpace j) :
    T ξ ∈ fockHeadColorSpace i := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, w, haj, rfl⟩ := hx
    have hForeign : ForeignSuffix i (a :: w) :=
      Or.inr ⟨a, w, rfl, fun hai => hij (hai.symm.trans haj)⟩
    have hComm := hT.2 (a :: w) hForeign fockVacuum (fockVacuum_mem_colorWordSpace i)
    rw [fockVacuum, fockWordSuffix_basis, List.nil_append] at hComm
    rw [hComm]
    exact fockWordSuffix_nonemptyColorSpace i _ _ (centered_fockColorLocal_vacuum i T hT hZero)
  | zero => simpa using (fockHeadColorSpace i).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using (fockHeadColorSpace i).add_mem ihx ihy
  | smul t x hx ih => simpa only [map_smul] using (fockHeadColorSpace i).smul_mem t ih

theorem fockHeadColorSpace_vacuum_coordinate (i : κ) (ξ : CircularFockSpace κ)
    (hξ : ξ ∈ fockHeadColorSpace i) : ξ [] = 0 := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, w, ha, rfl⟩ := hx
    simp [fockBasis, lp.single_apply_ne]
  | zero => rfl
  | add x y hx hy ihx ihy => change x [] + y [] = 0; rw [ihx, ihy, add_zero]
  | smul t x hx ih => change t • x [] = 0; rw [ih, smul_zero]

end EllipticLaw.Abstract
