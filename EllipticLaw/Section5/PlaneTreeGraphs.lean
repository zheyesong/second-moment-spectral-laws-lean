module

public import EllipticLaw.Section5.MarkedPlaneTrees
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Actual finite tree graphs underlying the recursive plane messages -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def markedPlaneVertices : MarkedPlaneTree → Type
  | .vertex _ _ => Unit
  | .attach branch trunk => markedPlaneVertices branch ⊕ markedPlaneVertices trunk

instance markedPlaneVerticesFintype (t : MarkedPlaneTree) : Fintype (markedPlaneVertices t) := by
  induction t with
  | vertex k ℓ => exact inferInstanceAs (Fintype Unit)
  | attach branch trunk hb ht =>
    letI := hb
    letI := ht
    exact inferInstanceAs (Fintype (markedPlaneVertices branch ⊕ markedPlaneVertices trunk))

instance markedPlaneVerticesDecidableEq (t : MarkedPlaneTree) : DecidableEq (markedPlaneVertices t) := by
  induction t with
  | vertex k ℓ => exact inferInstanceAs (DecidableEq Unit)
  | attach branch trunk hb ht =>
    letI := hb
    letI := ht
    exact inferInstanceAs (DecidableEq (markedPlaneVertices branch ⊕ markedPlaneVertices trunk))

def markedPlaneRoot : (t : MarkedPlaneTree) → markedPlaneVertices t
  | .vertex _ _ => ()
  | .attach _ trunk => Sum.inr (markedPlaneRoot trunk)

instance markedPlaneVerticesNonempty (t : MarkedPlaneTree) : Nonempty (markedPlaneVertices t) :=
  ⟨markedPlaneRoot t⟩

def markedPlaneGraph : (t : MarkedPlaneTree) → SimpleGraph (markedPlaneVertices t)
  | .vertex _ _ => ⊥
  | .attach branch trunk => (markedPlaneGraph branch).sum (markedPlaneGraph trunk) ⊔
      SimpleGraph.edge (Sum.inl (markedPlaneRoot branch)) (Sum.inr (markedPlaneRoot trunk))

def markedPlaneFirstMark : (t : MarkedPlaneTree) → markedPlaneVertices t → ℕ
  | .vertex k _, _ => k
  | .attach branch _, .inl v => markedPlaneFirstMark branch v
  | .attach _ trunk, .inr v => markedPlaneFirstMark trunk v

def markedPlaneSecondMark : (t : MarkedPlaneTree) → markedPlaneVertices t → ℕ
  | .vertex _ ℓ, _ => ℓ
  | .attach branch _, .inl v => markedPlaneSecondMark branch v
  | .attach _ trunk, .inr v => markedPlaneSecondMark trunk v

theorem markedPlaneFirstMark_attach (branch trunk : MarkedPlaneTree) :
    markedPlaneFirstMark (.attach branch trunk) =
      Sum.elim (markedPlaneFirstMark branch) (markedPlaneFirstMark trunk) := by
  funext v
  cases v <;> rfl

theorem markedPlaneSecondMark_attach (branch trunk : MarkedPlaneTree) :
    markedPlaneSecondMark (.attach branch trunk) =
      Sum.elim (markedPlaneSecondMark branch) (markedPlaneSecondMark trunk) := by
  funext v
  cases v <;> rfl

theorem isTree_sum_sup_edge {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree) (v : V) (w : W) :
    (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)).IsTree := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hG.connected.sum_sup_edge hH.connected, ?_⟩
  have hAdd := (G.sum H).card_edgeFinset_sup_edge
    (SimpleGraph.not_adj_sum_inl_inr v w) (by simp : Sum.inl v ≠ Sum.inr w)
  have hAdded : Nat.card (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)).edgeSet =
      Nat.card (G.sum H).edgeSet + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using hAdd
  have hSum : Nat.card (G.sum H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
    rw [Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]
  have hCardG := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  have hCardH := (SimpleGraph.isTree_iff_connected_and_card.mp hH).2
  rw [hAdded, hSum, Nat.card_sum]
  omega

theorem markedPlaneGraph_isTree (t : MarkedPlaneTree) : (markedPlaneGraph t).IsTree := by
  induction t with
  | vertex k ℓ =>
    change (⊥ : SimpleGraph Unit).IsTree
    exact SimpleGraph.IsTree.of_subsingleton
  | attach branch trunk hb ht => exact isTree_sum_sup_edge hb ht _ _

end EllipticLaw.Section5
