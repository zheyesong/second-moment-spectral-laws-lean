module

public import EllipticLaw.Model

/-!
# Ordered edges on an induced vertex set

Products over pairs with both endpoints in a predicate agree with products
over the ordered edges of the induced ordered subtype.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

def orderedEdgeLift (p : ι → Prop) (e : OrderedEdge {i // p i}) : OrderedEdge ι :=
  ⟨(e.1.1.val, e.1.2.val), e.property⟩

def inducedOrderedEdgeEquiv (p : ι → Prop) :
    OrderedEdge {i // p i} ≃ {e : OrderedEdge ι // p e.1.1 ∧ p e.1.2} where
  toFun e := ⟨orderedEdgeLift p e, e.1.1.property, e.1.2.property⟩
  invFun e := ⟨(⟨e.1.1.1, e.2.1⟩, ⟨e.1.1.2, e.2.2⟩), e.1.property⟩
  left_inv _e := rfl
  right_inv _e := rfl

theorem prod_induced_ordered_edges [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : OrderedEdge ι → ℂ) :
    (∏ e : OrderedEdge ι, if p e.1.1 ∧ p e.1.2 then f e else 1) =
      ∏ e : OrderedEdge {i // p i}, f (orderedEdgeLift p e) := by
  classical
  rw [← Finset.prod_filter]
  calc
    _ = ∏ e : {e : OrderedEdge ι // p e.1.1 ∧ p e.1.2}, f e.1 :=
      Finset.prod_subtype _ (by simp) _
    _ = _ := ((inducedOrderedEdgeEquiv p).prod_comp (fun e => f e.1)).symm

end EllipticLaw
