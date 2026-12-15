module

public import EllipticLaw.Section4.FockCircularOperators

/-! # Appending a fixed suffix to full-Fock vectors -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α]

def fockWordSuffix : List α → WordFockSpace α →L[ℂ] WordFockSpace α
  | [] => 1
  | a :: w => fockWordSuffix w * fockRightCreation a

theorem fockWordSuffix_basis (w v : List α) :
    fockWordSuffix w (fockBasis v) = fockBasis (v ++ w) := by
  induction w generalizing v with
  | nil => simp [fockWordSuffix]
  | cons a w ih =>
    change fockWordSuffix w (fockRightCreation a (fockBasis v)) = _
    rw [show fockRightCreation a (fockBasis v) = fockBasis (v ++ [a]) from
      fockRightCreation_single a v 1, ih]
    simp only [List.append_assoc, List.singleton_append]

def ColorWord {κ : Type*} (i : κ) (w : List (κ × Bool)) : Prop := ∀ a ∈ w, a.1 = i

def ForeignSuffix {κ : Type*} (i : κ) (w : List (κ × Bool)) : Prop :=
  w = [] ∨ ∃ a v, w = a :: v ∧ a.1 ≠ i

def fockColorWordSpace {κ : Type*} [DecidableEq κ] (i : κ) : Submodule ℂ (CircularFockSpace κ) :=
  Submodule.span ℂ {ξ | ∃ w, ColorWord i w ∧ ξ = fockBasis w}

variable {κ : Type*} [DecidableEq κ]

theorem fockBasis_mem_colorWordSpace (i : κ) (w : List (κ × Bool)) (hw : ColorWord i w) :
    fockBasis w ∈ fockColorWordSpace i := Submodule.subset_span ⟨w, hw, rfl⟩

theorem fockVacuum_mem_colorWordSpace (i : κ) :
    fockVacuum ∈ fockColorWordSpace i :=
  fockBasis_mem_colorWordSpace i [] (by simp [ColorWord])

theorem fockCreation_colorWordSpace (i : κ) (a : κ × Bool) (ha : a.1 = i)
    (ξ : CircularFockSpace κ) (hξ : ξ ∈ fockColorWordSpace i) :
    fockCreation a ξ ∈ fockColorWordSpace i := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [fockCreation_basis]
    exact fockBasis_mem_colorWordSpace i _ (by simpa [ColorWord] using And.intro ha hw)
  | zero => simpa using (fockColorWordSpace i).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using (fockColorWordSpace i).add_mem ihx ihy
  | smul t x hx ih => simpa only [map_smul] using (fockColorWordSpace i).smul_mem t ih

theorem fockAnnihilation_colorWordSpace (i : κ) (a : κ × Bool)
    (ξ : CircularFockSpace κ) (hξ : ξ ∈ fockColorWordSpace i) :
    ContinuousLinearMap.adjoint (fockCreation a) ξ ∈ fockColorWordSpace i := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    cases w with
    | nil => rw [← fockVacuum, fockAnnihilation_vacuum]; exact (fockColorWordSpace i).zero_mem
    | cons b w =>
      unfold fockBasis
      rw [fockAnnihilation_single]
      split_ifs
      · exact fockBasis_mem_colorWordSpace i w (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      · exact (fockColorWordSpace i).zero_mem
  | zero => simpa using (fockColorWordSpace i).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using (fockColorWordSpace i).add_mem ihx ihy
  | smul t x hx ih => simpa only [map_smul] using (fockColorWordSpace i).smul_mem t ih

theorem fockCreation_suffix_basis (a : κ × Bool) (v w : List (κ × Bool)) :
    fockCreation a (fockWordSuffix w (fockBasis v)) =
      fockWordSuffix w (fockCreation a (fockBasis v)) := by
  simp only [fockWordSuffix_basis, fockCreation_basis, List.cons_append]

theorem fockAnnihilation_suffix_basis (i : κ) (a : κ × Bool) (ha : a.1 = i)
    (v w : List (κ × Bool)) (hw : ForeignSuffix i w) :
    ContinuousLinearMap.adjoint (fockCreation a) (fockWordSuffix w (fockBasis v)) =
      fockWordSuffix w (ContinuousLinearMap.adjoint (fockCreation a) (fockBasis v)) := by
  rw [fockWordSuffix_basis]
  cases v with
  | nil =>
    rw [← fockVacuum, fockAnnihilation_vacuum, map_zero, List.nil_append]
    rcases hw with rfl | ⟨b, w, rfl, hb⟩
    · exact fockAnnihilation_vacuum a
    · unfold fockBasis
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      rw [fockAnnihilation_single, if_neg hab]
  | cons b v =>
    simp only [List.cons_append, fockBasis, fockAnnihilation_single]
    split_ifs
    · exact (fockWordSuffix_basis w v).symm
    · exact (map_zero _).symm

end EllipticLaw.Abstract
