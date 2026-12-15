module

public import EllipticLaw.Section5.PlaneTreeGraphs

/-! # Edge-product factorization when joining two finite graphs at their roots -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [CommMonoid R]

def graphEdgeProduct (G : SimpleGraph V) (f : Sym2 V → R) : R := by
  classical
  exact ∏ q ∈ G.edgeFinset, f q

theorem graphEdgeProduct_bot (f : Sym2 V → R) : graphEdgeProduct (⊥ : SimpleGraph V) f = 1 := by
  classical
  unfold graphEdgeProduct
  apply Finset.prod_eq_one
  intro q hq
  have hFalse : False := by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_bot,
    Set.mem_empty_iff_false] using hq
  exact hFalse.elim

theorem graphEdgeProduct_eq_edgeSet_product (G : SimpleGraph V) [Fintype G.edgeSet] (f : Sym2 V → R) :
    graphEdgeProduct G f = ∏ q : G.edgeSet, f q.val := by
  classical
  unfold graphEdgeProduct
  calc
    _ = ∏ q ∈ G.edgeFinset, f q := by
      apply Finset.prod_congr
      · ext q
        simp only [SimpleGraph.mem_edgeFinset]
      · intro q _
        rfl
    _ = _ := Finset.prod_subtype G.edgeFinset (fun q => SimpleGraph.mem_edgeFinset) f

theorem graphEdgeProduct_sum (G : SimpleGraph V) (H : SimpleGraph W) (f : Sym2 (V ⊕ W) → R) :
    graphEdgeProduct (G.sum H) f =
      graphEdgeProduct G (fun q => f (Sym2.map Sum.inl q)) *
        graphEdgeProduct H (fun q => f (Sym2.map Sum.inr q)) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  letI : Fintype H.edgeSet := Fintype.ofFinite _
  letI : Fintype (G.sum H).edgeSet := Fintype.ofFinite _
  let e := SimpleGraph.edgeSetSumEquiv (G := G) (H := H)
  rw [graphEdgeProduct_eq_edgeSet_product, graphEdgeProduct_eq_edgeSet_product,
    graphEdgeProduct_eq_edgeSet_product]
  have hLeft (q : G.edgeSet) : f (e.symm (Sum.inl q)).val = f (Sym2.map Sum.inl q.val) := by
    rcases q with ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | _ v w => rfl
  have hRight (q : H.edgeSet) : f (e.symm (Sum.inr q)).val = f (Sym2.map Sum.inr q.val) := by
    rcases q with ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | _ v w => rfl
  calc
    _ = ∏ q : G.edgeSet ⊕ H.edgeSet, f (e.symm q).val :=
      (Equiv.prod_comp e.symm (fun q => f q.val)).symm
    _ = _ := by rw [Fintype.prod_sum_type]; simp_rw [hLeft, hRight]

theorem graphEdgeProduct_sum_sup_edge (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (f : Sym2 (V ⊕ W) → R) :
    graphEdgeProduct (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)) f =
      f s(Sum.inl v, Sum.inr w) *
        graphEdgeProduct G (fun q => f (Sym2.map Sum.inl q)) *
          graphEdgeProduct H (fun q => f (Sym2.map Sum.inr q)) := by
  classical
  letI : DecidableRel (G.sum H).Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)).Adj :=
    fun _ _ => Classical.propDecidable _
  have hAdd : graphEdgeProduct (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)) f =
      f s(Sum.inl v, Sum.inr w) * graphEdgeProduct (G.sum H) f := by
    unfold graphEdgeProduct
    calc
      _ = ∏ q ∈ insert s(Sum.inl v, Sum.inr w) (G.sum H).edgeFinset, f q := by
        apply Finset.prod_congr
        · rw [← Finset.coe_inj]
          simp only [SimpleGraph.coe_edgeFinset, Finset.coe_insert, SimpleGraph.edgeSet_sup,
            SimpleGraph.edgeSet_edge_of_ne (by simp : Sum.inl v ≠ Sum.inr w), Set.union_singleton]
        · intro q _
          rfl
      _ = f s(Sum.inl v, Sum.inr w) * ∏ q ∈ (G.sum H).edgeFinset, f q := by
        rw [Finset.prod_insert]
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sum_adj, not_false_eq_true]
      _ = _ := by
        congr 1
  rw [hAdd, graphEdgeProduct_sum, mul_assoc]

end EllipticLaw.Section5
