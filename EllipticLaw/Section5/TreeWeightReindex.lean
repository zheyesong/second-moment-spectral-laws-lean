module

public import EllipticLaw.Section5.TreeConvergenceConditions
public import EllipticLaw.Section5.PlaneTreeGraphs

/-! # Marked tree statistics do not depend on the names of their vertices -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem markedTreeWeight_map_equiv {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (e : V ≃ W) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) :
    markedTreeWeight (G.map e.toEmbedding) S hSym a
      (fun w => k (e.symm w)) (fun w => ℓ (e.symm w)) = markedTreeWeight G S hSym a k ℓ := by
  classical
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel (G.map e.toEmbedding).Adj := fun _ _ => Classical.propDecidable _
  unfold markedTreeWeight
  congr 1
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι)).symm
  intro ψ
  change (∏ q ∈ (G.map e.toEmbedding).edgeFinset, (treeEdgeLabelWeight S hSym ψ q : ℂ)) *
      (∏ w : W, a (ψ w) ^ k (e.symm w) * star (a (ψ w)) ^ ℓ (e.symm w)) =
    (∏ q ∈ G.edgeFinset, (treeEdgeLabelWeight S hSym (fun v => ψ (e v)) q : ℂ)) *
      (∏ v : V, a (ψ (e v)) ^ k v * star (a (ψ (e v))) ^ ℓ v)
  congr 1
  · have hEdges : (G.map e.toEmbedding).edgeFinset = G.edgeFinset.map e.toEmbedding.sym2Map := by
      rw [← Finset.coe_inj]
      push_cast
      exact G.edgeSet_map e.toEmbedding
    rw [hEdges, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro q _
    induction q using Sym2.inductionOn with
    | _ v w => rfl
  · simpa only [Equiv.symm_apply_apply] using
      (Equiv.prod_comp e (fun w => a (ψ w) ^ k (e.symm w) * star (a (ψ w)) ^ ℓ (e.symm w))).symm

end EllipticLaw.Section5
