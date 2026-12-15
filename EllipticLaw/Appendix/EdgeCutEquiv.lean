module

public import EllipticLaw.Appendix.WeightedBipartition

/-! # Crossing unordered edges are in bijection with left-right vertex pairs -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem edgeCrosses_not_right_of_left {J : Finset ι} {e : OrderedEdge ι}
    (h : edgeCrosses J e) (hi : e.1.1 ∈ J) : e.1.2 ∉ J := by
  rcases h with h | h
  · exact h.2
  · exact (h.1 hi).elim

theorem edgeCrosses_right_of_not_left {J : Finset ι} {e : OrderedEdge ι}
    (h : edgeCrosses J e) (hi : e.1.1 ∉ J) : e.1.2 ∈ J := by
  rcases h with h | h
  · exact (hi h.1).elim
  · exact h.2

def cutPairEdge (J : Finset ι) (p : {i // i ∈ J} × {j // j ∉ J}) : OrderedEdge ι :=
  if h : p.1.1 < p.2.1 then ⟨(p.1.1,p.2.1),h⟩ else
    ⟨(p.2.1,p.1.1),by
      have hn : p.2.1 ≠ p.1.1 := by intro he; exact p.2.2 (he ▸ p.1.2)
      exact lt_of_le_of_ne (le_of_not_gt h) hn⟩

theorem cutPairEdge_crosses (J : Finset ι) (p : {i // i ∈ J} × {j // j ∉ J}) :
    edgeCrosses J (cutPairEdge J p) := by
  unfold cutPairEdge
  split_ifs with h
  · exact Or.inl ⟨p.1.2,p.2.2⟩
  · exact Or.inr ⟨p.2.2,p.1.2⟩

def crossingEdgePair (J : Finset ι) (e : {e : OrderedEdge ι // edgeCrosses J e}) :
    {i // i ∈ J} × {j // j ∉ J} :=
  if hi : e.1.1.1 ∈ J then
    (⟨e.1.1.1,hi⟩,⟨e.1.1.2,edgeCrosses_not_right_of_left e.2 hi⟩)
  else (⟨e.1.1.2,edgeCrosses_right_of_not_left e.2 hi⟩,⟨e.1.1.1,hi⟩)

def edgeCutEquiv (J : Finset ι) : {e : OrderedEdge ι // edgeCrosses J e} ≃
    {i // i ∈ J} × {j // j ∉ J} where
  toFun := crossingEdgePair J
  invFun p := ⟨cutPairEdge J p,cutPairEdge_crosses J p⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases hi : e.1.1.1 ∈ J
    · simp [crossingEdgePair,cutPairEdge,hi,e.1.2]
    · simp [crossingEdgePair,cutPairEdge,hi,not_lt_of_gt e.1.2]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;>
      by_cases h : p.1.1 < p.2.1 <;>
      simp [crossingEdgePair,cutPairEdge,h,p.1.2,p.2.2]

end EllipticLaw
