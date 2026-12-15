module

public import EllipticLaw.Appendix.ConcatenatedCoordinateConcentration

/-! # Splitting a finite product into two concatenated independent coordinate groups -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def splitConcatenatedEquiv (d : ι → ℕ) (J : Finset ι) :
    ((i : ι) → Coordinates (d i)) ≃ᵐ
      Coordinates (blockCoordinateCount (fun i : {i // i ∈ J} => d i.1)) ×
      Coordinates (blockCoordinateCount (fun i : {i // i ∉ J} => d i.1)) := by
  classical
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun i => Coordinates (d i)) (fun i => i ∈ J)).trans
    ((flattenCoordinateBlocksEquiv (fun i : {i // i ∈ J} => d i.1)).prodCongr
      (flattenCoordinateBlocksEquiv (fun i : {i // i ∉ J} => d i.1)))

theorem splitConcatenatedEquiv_measurePreserving (d : ι → ℕ) (J : Finset ι)
    (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (splitConcatenatedEquiv d J) (Measure.pi ν)
      ((concatenatedCoordinateLaw (fun i : {i // i ∈ J} => d i.1) (fun i => ν i.1)).prod
        (concatenatedCoordinateLaw (fun i : {i // i ∉ J} => d i.1) (fun i => ν i.1))) := by
  classical
  have hL : MeasurePreserving (flattenCoordinateBlocksEquiv (fun i : {i // i ∈ J} => d i.1))
      (Measure.pi (fun i : {i // i ∈ J} => ν i.1))
      (concatenatedCoordinateLaw (fun i : {i // i ∈ J} => d i.1) (fun i => ν i.1)) :=
    ⟨(flattenCoordinateBlocksEquiv _).measurable,rfl⟩
  have hR : MeasurePreserving (flattenCoordinateBlocksEquiv (fun i : {i // i ∉ J} => d i.1))
      (Measure.pi (fun i : {i // i ∉ J} => ν i.1))
      (concatenatedCoordinateLaw (fun i : {i // i ∉ J} => d i.1) (fun i => ν i.1)) :=
    ⟨(flattenCoordinateBlocksEquiv _).measurable,rfl⟩
  have hSplit := measurePreserving_piEquivPiSubtypeProd ν (fun i => i ∈ J)
  have hF : Subtype.fintype (fun i : ι => i ∈ J) = Finset.Subtype.fintype J := Subsingleton.elim _ _
  rw [hF] at hSplit
  exact (hL.prod hR).comp hSplit

theorem splitConcatenatedEquiv_symm_of_mem (d : ι → ℕ) (J : Finset ι)
    (y : Coordinates (blockCoordinateCount (fun i : {i // i ∈ J} => d i.1)))
    (z : Coordinates (blockCoordinateCount (fun i : {i // i ∉ J} => d i.1)))
    {b : ι} (hb : b ∈ J) :
    (splitConcatenatedEquiv d J).symm (y,z) b =
      unflattenCoordinateBlocks (fun i : {i // i ∈ J} => d i.1) y ⟨b,hb⟩ := by
  classical
  simp [splitConcatenatedEquiv,hb,flattenCoordinateBlocksEquiv,MeasurableEquiv.prodCongr,Equiv.prodCongr]

theorem splitConcatenatedEquiv_symm_of_notMem (d : ι → ℕ) (J : Finset ι)
    (y : Coordinates (blockCoordinateCount (fun i : {i // i ∈ J} => d i.1)))
    (z : Coordinates (blockCoordinateCount (fun i : {i // i ∉ J} => d i.1)))
    {b : ι} (hb : b ∉ J) :
    (splitConcatenatedEquiv d J).symm (y,z) b =
      unflattenCoordinateBlocks (fun i : {i // i ∉ J} => d i.1) z ⟨b,hb⟩ := by
  classical
  simp [splitConcatenatedEquiv,hb,flattenCoordinateBlocksEquiv,MeasurableEquiv.prodCongr,Equiv.prodCongr]

end EllipticLaw
