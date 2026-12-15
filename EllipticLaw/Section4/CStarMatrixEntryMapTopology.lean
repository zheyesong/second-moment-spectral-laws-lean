module

public import EllipticLaw.Section4.CStarMatrixEntryMap

/-! # Continuity of entrywise maps between finite C-star matrix algebras -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι A B : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem cstarMatrixEntryMap_continuous (f : A →⋆ₐ[ℂ] B) (hf : Continuous f) :
    Continuous (cstarMatrixEntryMap (ι := ι) f) := by
  let eA : Matrix ι ι A ≃L[ℂ] CStarMatrix ι ι A := CStarMatrix.ofMatrixL
  let eB : Matrix ι ι B ≃L[ℂ] CStarMatrix ι ι B := CStarMatrix.ofMatrixL
  have hEntries : Continuous (fun X : CStarMatrix ι ι A => fun i j => f (eA.symm X i j)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact hf.comp ((continuous_apply j).comp ((continuous_apply i).comp eA.symm.continuous))
  exact eB.continuous.comp hEntries

end EllipticLaw.Section4
