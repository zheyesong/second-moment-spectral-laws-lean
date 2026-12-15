module

public import EllipticLaw.Section5.RootedGraphReindex
public import EllipticLaw.Section5.PlaneTreeGraphWeights

/-! # Summing a stochastic leaf preserves every other root-conditioned tree sum -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem stochastic_leaf_message_sum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (H : SimpleGraph V) (w r : V)
    (K : Profile ι) (hSym : ∀ i j, K i j = K j i)
    (hRows : ∀ i, (∑ j, K i j) = 1) (i : ι) :
    rootedMarkedGraphMessage ((⊥ : SimpleGraph Unit).sum H ⊔
      SimpleGraph.edge (Sum.inl ()) (Sum.inr w)) K hSym (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (Sum.inr r) i =
    rootedMarkedGraphMessage H K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) r i := by
  classical
  have hSum : rootedMarkedGraphMessage ((⊥ : SimpleGraph Unit).sum H ⊔
      SimpleGraph.edge (Sum.inl ()) (Sum.inr w)) K hSym (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (Sum.inr r) i =
      ∑ p : (Unit → ι) × (V → ι), if p.2 r = i then
        (K (p.2 w) (p.1 ()) : ℂ) *
          markedGraphLabelWeight H K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) p.2 else 0 := by
    unfold rootedMarkedGraphMessage
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Unit V ι)
    intro φ
    change (if φ (Sum.inr r) = i then _ else 0) = (if φ (Sum.inr r) = i then _ else 0)
    congr 1
    have hFst : ((Equiv.sumArrowEquivProdArrow Unit V ι) φ).1 = fun u => φ (Sum.inl u) := rfl
    have hSnd : ((Equiv.sumArrowEquivProdArrow Unit V ι) φ).2 = fun u => φ (Sum.inr u) := rfl
    rw [hFst, hSnd]
    have h := markedGraphLabelWeight_sum_sup_edge (⊥ : SimpleGraph Unit) H () w K hSym
      (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) φ
    simpa only [Sum.elim_zero_zero, markedGraphLabelWeight, graphEdgeProduct_bot,
      pow_zero, one_pow, star_one, mul_one, Finset.prod_const_one, one_mul] using h
  rw [hSum, Fintype.sum_prod_type, Finset.sum_comm]
  unfold rootedMarkedGraphMessage
  apply Finset.sum_congr rfl
  intro ψ _
  by_cases hψ : ψ r = i
  · simp only [if_pos hψ, ← Finset.sum_mul]
    have hK : (∑ φ : Unit → ι, (K (ψ w) (φ ()) : ℂ)) = 1 := by
      calc
        _ = ∑ j : ι, (K (ψ w) j : ℂ) := by
          apply Fintype.sum_equiv (unitLabelEquiv ι)
          intro φ; rfl
        _ = 1 := by rw [← Complex.ofReal_sum, hRows, Complex.ofReal_one]
    rw [hK, one_mul]
  · simp only [if_neg hψ, Finset.sum_const_zero]

end EllipticLaw.Section5
