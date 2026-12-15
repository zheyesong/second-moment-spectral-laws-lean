module

public import EllipticLaw.Section5.GraphLeafDecomposition

/-! # Root-conditioned graph sums are invariant under renaming vertices -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem markedGraphLabelWeight_map_equiv {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (e : V ≃ W) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) (ψ : W → ι) :
    markedGraphLabelWeight (G.map e.toEmbedding) S hSym a
      (fun w => k (e.symm w)) (fun w => ℓ (e.symm w)) ψ =
      markedGraphLabelWeight G S hSym a k ℓ (fun v => ψ (e v)) := by
  classical
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel (G.map e.toEmbedding).Adj := fun _ _ => Classical.propDecidable _
  unfold markedGraphLabelWeight graphEdgeProduct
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

theorem rootedMarkedGraphMessage_comap_equiv {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (e : V ≃ W) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : W → ℕ) (r : V) (i : ι) :
    rootedMarkedGraphMessage (G.comap e) S hSym a (fun v => k (e v)) (fun v => ℓ (e v)) r i =
      rootedMarkedGraphMessage G S hSym a k ℓ (e r) i := by
  classical
  unfold rootedMarkedGraphMessage
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι))
  intro φ
  change (if φ r = i then _ else 0) =
    (if φ (e.symm (e r)) = i then _ else 0)
  simp only [Equiv.symm_apply_apply]
  congr 1
  have h := markedGraphLabelWeight_map_equiv G e.symm S hSym a k ℓ φ
  rw [SimpleGraph.map_symm] at h
  have hFun : (Equiv.arrowCongr e (Equiv.refl ι)) φ = fun v => φ (e.symm v) := rfl
  rw [hFun]
  exact h

end EllipticLaw.Section5
