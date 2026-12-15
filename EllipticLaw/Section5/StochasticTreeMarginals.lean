module

public import EllipticLaw.Section5.StochasticLeafMessages

/-! # Every vertex has a uniform marginal in a stochastic finite-tree label sum -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem stochastic_leaf_removal {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (w : {x : V // x ≠ v}) (hAdj : G.Adj v w.val)
    (hUnique : ∀ x, G.Adj v x → x = w.val) (r : {x : V // x ≠ v})
    (K : Profile ι) (hSym : ∀ i j, K i j = K j i)
    (hRows : ∀ i, (∑ j, K i j) = 1) (i : ι) :
    rootedMarkedGraphMessage G K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) r.val i =
      rootedMarkedGraphMessage (G.induce {x : V | x ≠ v}) K hSym
        (fun _ => 1) (fun _ => 0) (fun _ => 0) r i := by
  have h := rootedMarkedGraphMessage_comap_equiv G (splitVertexEquiv v) K hSym
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (Sum.inr r) i
  rw [graph_leaf_comap G v w hAdj hUnique] at h
  exact h.symm.trans (stochastic_leaf_message_sum _ w r K hSym hRows i)

theorem subsingleton_root_message {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Subsingleton V] (G : SimpleGraph V) (r : V)
    (K : Profile ι) (hSym : ∀ i j, K i j = K j i) (i : ι) :
    rootedMarkedGraphMessage G K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) r i = 1 := by
  classical
  letI : Unique V := ⟨⟨r⟩, fun v => Subsingleton.elim v r⟩
  have hG : G = ⊥ := by ext a b; simp [Subsingleton.elim a b]
  rw [hG]
  unfold rootedMarkedGraphMessage
  calc
    _ = ∑ j : ι, if j = i then (1 : ℂ) else 0 := by
      apply Fintype.sum_equiv (Equiv.funUnique V ι)
      intro φ
      simp only [markedGraphLabelWeight, graphEdgeProduct_bot, pow_zero, mul_one,
        Finset.prod_const_one]
      rfl
    _ = 1 := by simp

theorem stochastic_tree_root_message {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hTree : G.IsTree) (r : V)
    (K : Profile ι) (hSym : ∀ i j, K i j = K j i)
    (hRows : ∀ i, (∑ j, K i j) = 1) (i : ι) :
    rootedMarkedGraphMessage G K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) r i = 1 := by
  classical
  have hAux : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (H : SimpleGraph W), H.IsTree → ∀ r : W,
        rootedMarkedGraphMessage H K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) r i = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ hCard H hH r
      by_cases hSub : Subsingleton W
      · letI := hSub
        exact subsingleton_root_message H r K hSym i
      · letI : Nontrivial W := not_subsingleton_iff_nontrivial.mp hSub
        letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
        obtain ⟨u, v, huv, hu, hv⟩ := hH.exists_ne_and_degree_eq_one
        obtain ⟨v, hvr, hdeg⟩ : ∃ v : W, v ≠ r ∧ H.degree v = 1 := by
          by_cases hur : u = r
          · exact ⟨v, by intro h; exact huv (hur.trans h.symm), hv⟩
          · exact ⟨u, hur, hu⟩
        obtain ⟨w, hw, hUnique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
        have hwv : w ≠ v := fun h => H.irrefl (by simpa only [h] using hw)
        let J := H.induce {x : W | x ≠ v}
        have hSet : {x : W | x ≠ v} = ({v} : Set W)ᶜ := by ext x; simp
        have hJ : J.IsTree := ⟨by
          change (H.induce {x : W | x ≠ v}).Connected
          rw [hSet]
          exact hH.connected.induce_compl_singleton_of_degree_eq_one hdeg,
          hH.isAcyclic.induce _⟩
        have hSmall : Fintype.card {x : W // x ≠ v} < n := by
          rw [← hCard]
          exact Fintype.card_subtype_lt (x := v) (by simp)
        rw [stochastic_leaf_removal H v ⟨w, hwv⟩ hw hUnique ⟨r, Ne.symm hvr⟩ K hSym hRows i]
        exact ih _ hSmall _ rfl J hJ ⟨r, Ne.symm hvr⟩
  exact hAux _ V rfl G hTree r

end EllipticLaw.Section5
