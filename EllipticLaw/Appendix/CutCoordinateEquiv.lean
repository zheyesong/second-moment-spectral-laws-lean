module

public import EllipticLaw.Appendix.EdgeCutEquiv

/-! # Crossing coefficient coordinates oriented from the left group to the right group -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def dependentPairSwap {E A : Type*} (p : E → Prop) [DecidablePred p] :
    (E × (A × A)) ≃ (E × (A × A)) where
  toFun x := (x.1,if p x.1 then x.2 else (x.2.2,x.2.1))
  invFun x := (x.1,if p x.1 then x.2 else (x.2.2,x.2.1))
  left_inv x := by rcases x with ⟨e,a,b⟩; by_cases h : p e <;> simp [h]
  right_inv x := by rcases x with ⟨e,a,b⟩; by_cases h : p e <;> simp [h]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def cutCoordinateEquiv (J : Finset ι) (d : ℕ) :
    ({e : OrderedEdge ι // edgeCrosses J e} × (Fin d × Fin d)) ≃
      (({i // i ∈ J} × Fin d) × ({j // j ∉ J} × Fin d)) :=
  ((dependentPairSwap (A := Fin d) (fun e : {e : OrderedEdge ι // edgeCrosses J e} => e.1.1.1 ∈ J)).trans
    ((edgeCutEquiv J).prodCongr (Equiv.refl (Fin d × Fin d)))).trans
      (Equiv.prodProdProdComm _ _ _ _)

theorem cutCoordinateEquiv_of_left {J : Finset ι} {d : ℕ}
    (e : {e : OrderedEdge ι // edgeCrosses J e}) (i j : Fin d) (hi : e.1.1.1 ∈ J) :
    cutCoordinateEquiv J d (e,(i,j)) =
      ((⟨e.1.1.1,hi⟩,i),(⟨e.1.1.2,edgeCrosses_not_right_of_left e.2 hi⟩,j)) := by
  simp [cutCoordinateEquiv,dependentPairSwap,edgeCutEquiv,crossingEdgePair,hi,Equiv.prodProdProdComm]

theorem cutCoordinateEquiv_of_right {J : Finset ι} {d : ℕ}
    (e : {e : OrderedEdge ι // edgeCrosses J e}) (i j : Fin d) (hi : e.1.1.1 ∉ J) :
    cutCoordinateEquiv J d (e,(i,j)) =
      ((⟨e.1.1.2,edgeCrosses_right_of_not_left e.2 hi⟩,j),(⟨e.1.1.1,hi⟩,i)) := by
  simp [cutCoordinateEquiv,dependentPairSwap,edgeCutEquiv,crossingEdgePair,hi,Equiv.prodProdProdComm]

end EllipticLaw
