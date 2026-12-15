module
public import EllipticLaw.Section4.VonNeumannFiniteAmplification
public import EllipticLaw.Section4.CStarMatrixEntryMap

/-! # The concrete amplification is star-algebra isomorphic to finite matrices -/
@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance vonNeumannAlgebra_normClosed (A : VonNeumannAlgebra H) :
    IsClosed (A.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  change IsClosed (A : Set (H →L[ℂ] H))
  rw [← A.centralizer_centralizer]
  exact Set.isClosed_centralizer _

def vonNeumannAmplificationMatrixMap (A : VonNeumannAlgebra H) :
    CStarMatrix ι ι A.toStarSubalgebra →⋆ₐ[ℂ] (vonNeumannFiniteAmplification (ι := ι) A).toStarSubalgebra :=
  let f : CStarMatrix ι ι A.toStarSubalgebra →⋆ₐ[ℂ] (FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) :=
    (hilbertMatrixRepresentation (ι := ι) (H := H)).comp
      (cstarMatrixEntryMap A.toStarSubalgebra.subtype)
  f.codRestrict _ (fun X => vonNeumannFiniteAmplification_block_mem A (fun i j => X i j))

theorem vonNeumannAmplificationMatrixMap_apply (A : VonNeumannAlgebra H)
    (X : CStarMatrix ι ι A.toStarSubalgebra) :
    (vonNeumannAmplificationMatrixMap A X : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) =
      hilbertBlockOperator (fun i j => (X i j : H →L[ℂ] H)) := rfl

theorem vonNeumannAmplificationMatrixMap_entry (A : VonNeumannAlgebra H)
    (X : CStarMatrix ι ι A.toStarSubalgebra) (i j : ι) :
    hilbertOperatorEntry (vonNeumannAmplificationMatrixMap A X) i j = (X i j : H →L[ℂ] H) :=
  hilbertOperatorEntry_block _ i j

theorem vonNeumannAmplificationMatrixMap_bijective (A : VonNeumannAlgebra H) :
    Function.Bijective (vonNeumannAmplificationMatrixMap (ι := ι) A) := by
  constructor
  · intro X Y h
    apply CStarMatrix.ext
    intro i j
    apply Subtype.ext
    have hv : (vonNeumannAmplificationMatrixMap A X : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) =
        (vonNeumannAmplificationMatrixMap A Y : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) := congrArg Subtype.val h
    have hh := congrArg (fun V : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H => hilbertOperatorEntry V i j) hv
    simpa only [vonNeumannAmplificationMatrixMap_entry] using hh
  · intro T
    let X : CStarMatrix ι ι A.toStarSubalgebra := CStarMatrix.ofMatrix (fun i j =>
      ⟨hilbertOperatorEntry T i j, (vonNeumannFiniteAmplification_mem_iff A T).mp T.property i j⟩)
    refine ⟨X, ?_⟩
    apply Subtype.ext
    apply hilbertOperator_ext
    intro i j
    rw [vonNeumannAmplificationMatrixMap_entry]
    rfl

def vonNeumannAmplificationMatrixEquiv (A : VonNeumannAlgebra H) :
    CStarMatrix ι ι A.toStarSubalgebra ≃⋆ₐ[ℂ] (vonNeumannFiniteAmplification (ι := ι) A).toStarSubalgebra :=
  StarAlgEquiv.ofBijective _ (vonNeumannAmplificationMatrixMap_bijective A)

end EllipticLaw.Section4
