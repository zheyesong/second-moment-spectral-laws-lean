module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # The unital star-algebra map induced entrywise on C-star matrices -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι A B : Type*} [Fintype ι] [DecidableEq ι]
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

def cstarMatrixEntryMap (f : A →⋆ₐ[ℂ] B) : CStarMatrix ι ι A →⋆ₐ[ℂ] CStarMatrix ι ι B where
  toFun X := CStarMatrix.ofMatrix (fun i j => f (X i j))
  map_zero' := by ext i j; exact map_zero f
  map_one' := by
    apply CStarMatrix.ext
    intro i j
    change f (if i = j then 1 else 0) = if i = j then 1 else 0
    by_cases h : i = j <;> simp [h]
  map_add' X Y := by ext i j; exact map_add f _ _
  map_mul' X Y := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, CStarMatrix.mul_apply, map_sum, map_mul]
  commutes' c := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, CStarMatrix.algebraMap_apply]
    by_cases h : i = j
    · simp only [if_pos h]
      exact f.commutes c
    · simp [h]
  map_star' X := by ext i j; exact map_star f (X j i)

theorem cstarMatrixEntryMap_apply (f : A →⋆ₐ[ℂ] B) (X : CStarMatrix ι ι A) (i j : ι) :
    cstarMatrixEntryMap f X i j = f (X i j) := rfl

theorem cstarMatrixEntryMap_inverse (f : A →⋆ₐ[ℂ] B) {X : CStarMatrix ι ι A} (hX : IsUnit X) :
    cstarMatrixEntryMap f (Ring.inverse X) = Ring.inverse (cstarMatrixEntryMap f X) :=
  hX.map_ringInverse (cstarMatrixEntryMap f)

end EllipticLaw.Section4
