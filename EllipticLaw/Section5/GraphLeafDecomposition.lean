module

public import EllipticLaw.Section5.RootedMarkedGraphMessages
public import Mathlib.Logic.Equiv.Prod

/-! # Splitting a leaf from an arbitrary finite graph -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def splitVertexEquiv {V : Type*} [DecidableEq V] (v : V) :
    Unit ⊕ {x : V // x ≠ v} ≃ V where
  toFun := Sum.elim (fun _ => v) Subtype.val
  invFun x := if h : x = v then Sum.inl () else Sum.inr ⟨x, h⟩
  left_inv x := by
    cases x with
    | inl u => cases u; simp
    | inr w => simp [w.property]
  right_inv x := by
    dsimp
    by_cases h : x = v <;> simp [h]

theorem splitVertexEquiv_inl {V : Type*} [DecidableEq V] (v : V) :
    splitVertexEquiv v (Sum.inl ()) = v := rfl

theorem splitVertexEquiv_inr {V : Type*} [DecidableEq V] (v : V) (w : {x : V // x ≠ v}) :
    splitVertexEquiv v (Sum.inr w) = w.val := rfl

theorem graph_leaf_comap {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (w : {x : V // x ≠ v}) (hAdj : G.Adj v w.val)
    (hUnique : ∀ x, G.Adj v x → x = w.val) :
    G.comap (splitVertexEquiv v) =
      (⊥ : SimpleGraph Unit).sum (G.induce {x : V | x ≠ v}) ⊔
        SimpleGraph.edge (Sum.inl ()) (Sum.inr w) := by
  ext a b
  cases a with
  | inl u =>
    cases u
    cases b with
    | inl u => cases u; simp [SimpleGraph.comap_adj, splitVertexEquiv, SimpleGraph.sum_adj, SimpleGraph.edge_adj]
    | inr b =>
      have hIff : G.Adj v b.val ↔ b = w := by
        constructor
        · intro h; exact Subtype.ext (hUnique b.val h)
        · intro h; subst b; exact hAdj
      simpa [SimpleGraph.comap_adj, splitVertexEquiv, SimpleGraph.sum_adj, SimpleGraph.edge_adj] using hIff
  | inr a =>
    cases b with
    | inl u =>
      cases u
      have hIff : G.Adj a.val v ↔ a = w := by
        constructor
        · intro h; exact Subtype.ext (hUnique a.val h.symm)
        · intro h; subst a; exact hAdj.symm
      simpa [SimpleGraph.comap_adj, splitVertexEquiv, SimpleGraph.sum_adj, SimpleGraph.edge_adj] using hIff
    | inr b =>
      simp [SimpleGraph.comap_adj, splitVertexEquiv, SimpleGraph.sum_adj, SimpleGraph.edge_adj,
        SimpleGraph.induce_adj]

end EllipticLaw.Section5
