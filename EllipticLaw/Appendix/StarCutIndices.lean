module

public import EllipticLaw.Appendix.NumericStarBlocks
public import EllipticLaw.Appendix.CutCoordinateEquiv
public import EllipticLaw.Appendix.SplitConcatenatedCoordinates

/-! # Coordinate indices for a cut with the diagonal placed in the left group -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def starCutBlocks (J : Finset ι) : Finset (Option ι) := insert none (J.image some)

@[simp] theorem starCutBlocks_none (J : Finset ι) : (none : Option ι) ∈ starCutBlocks J := by simp [starCutBlocks]

@[simp] theorem starCutBlocks_some (J : Finset ι) (j : ι) : some j ∈ starCutBlocks J ↔ j ∈ J := by simp [starCutBlocks]

variable (P : PairLaw) (D : DiagonalLaw)

abbrev StarCutLeftIndex (J : Finset ι) := Fin D.dim ⊕ ({i // i ∈ J} × Fin P.dim)
abbrev StarCutRightIndex (J : Finset ι) := {j // j ∉ J} × Fin P.dim
abbrev StarCutLeftSigma (J : Finset ι) :=
  (b : {b : Option ι // b ∈ starCutBlocks J}) × Fin (starNumericDimension P D b.1)
abbrev StarCutRightSigma (J : Finset ι) :=
  (b : {b : Option ι // b ∉ starCutBlocks J}) × Fin (starNumericDimension P D b.1)

def starCutLeftIndexEquiv (J : Finset ι) : StarCutLeftIndex P D J ≃ StarCutLeftSigma P D J where
  toFun a := match a with
    | .inl i => ⟨⟨none,starCutBlocks_none J⟩,i⟩
    | .inr p => ⟨⟨some p.1.1,(starCutBlocks_some J p.1.1).mpr p.1.2⟩,p.2⟩
  invFun a := match a with
    | ⟨⟨none,_⟩,i⟩ => .inl i
    | ⟨⟨some j,hj⟩,i⟩ => .inr (⟨j,(starCutBlocks_some J j).mp hj⟩,i)
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨⟨b,hb⟩,i⟩; cases b <;> rfl

def starCutRightIndexEquiv (J : Finset ι) : StarCutRightIndex P J ≃ StarCutRightSigma P D J where
  toFun a := ⟨⟨some a.1.1,by simpa only [starCutBlocks_some] using a.1.2⟩,a.2⟩
  invFun a := match a with
    | ⟨⟨none,hb⟩,_⟩ => False.elim (hb (starCutBlocks_none J))
    | ⟨⟨some j,hj⟩,i⟩ => (⟨j,by simpa only [starCutBlocks_some] using hj⟩,i)
  left_inv a := rfl
  right_inv a := by
    rcases a with ⟨⟨b,hb⟩,i⟩
    cases b with
    | none => exact (hb (starCutBlocks_none J)).elim
    | some j => rfl

def starCutLeftFinEquiv (J : Finset ι) : StarCutLeftIndex P D J ≃
    Fin (blockCoordinateCount (fun b : {b : Option ι // b ∈ starCutBlocks J} => starNumericDimension P D b.1)) :=
  (starCutLeftIndexEquiv P D J).trans (Fintype.equivFin (StarCutLeftSigma P D J))

def starCutRightFinEquiv (J : Finset ι) : StarCutRightIndex P J ≃
    Fin (blockCoordinateCount (fun b : {b : Option ι // b ∉ starCutBlocks J} => starNumericDimension P D b.1)) :=
  (starCutRightIndexEquiv P D J).trans (Fintype.equivFin (StarCutRightSigma P D J))

abbrev StarCutLeftVector (J : Finset ι) :=
  Coordinates (blockCoordinateCount (fun b : {b : Option ι // b ∈ starCutBlocks J} => starNumericDimension P D b.1))
abbrev StarCutRightVector (J : Finset ι) :=
  Coordinates (blockCoordinateCount (fun b : {b : Option ι // b ∉ starCutBlocks J} => starNumericDimension P D b.1))

def starCutNumericEquiv (J : Finset ι) :
    ((b : Option ι) → Coordinates (starNumericDimension P D b)) ≃ᵐ
      StarCutLeftVector P D J × StarCutRightVector P D J :=
  splitConcatenatedEquiv (starNumericDimension P D) (starCutBlocks J)

theorem starCutNumeric_decode_left (J : Finset ι) (y : StarCutLeftVector P D J) (z : StarCutRightVector P D J)
    (j : {j // j ∈ J}) (i : Fin P.dim) :
    (starCutNumericEquiv P D J).symm (y,z) (some j.1) i = y (starCutLeftFinEquiv P D J (.inr (j,i))) := by
  rw [starCutNumericEquiv,splitConcatenatedEquiv_symm_of_mem _ _ _ _ ((starCutBlocks_some J j.1).mpr j.2),
    unflattenCoordinateBlocks_apply]
  rfl

theorem starCutNumeric_decode_right (J : Finset ι) (y : StarCutLeftVector P D J) (z : StarCutRightVector P D J)
    (j : {j // j ∉ J}) (i : Fin P.dim) :
    (starCutNumericEquiv P D J).symm (y,z) (some j.1) i = z (starCutRightFinEquiv P D J (j,i)) := by
  rw [starCutNumericEquiv,splitConcatenatedEquiv_symm_of_notMem _ _ _ _
    (by simpa only [starCutBlocks_some] using j.2),unflattenCoordinateBlocks_apply]
  rfl

theorem starCutNumeric_decode_diagonal (J : Finset ι) (y : StarCutLeftVector P D J) (z : StarCutRightVector P D J)
    (i : Fin D.dim) :
    (starCutNumericEquiv P D J).symm (y,z) none i = y (starCutLeftFinEquiv P D J (.inl i)) := by
  rw [starCutNumericEquiv,splitConcatenatedEquiv_symm_of_mem _ _ _ _ (starCutBlocks_none J),
    unflattenCoordinateBlocks_apply]
  rfl

end EllipticLaw
