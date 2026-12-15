module

public import EllipticLaw.Section5.GraphEdgeProducts
public import EllipticLaw.Section5.TreeWeightReindex

/-! # Root-conditioned label sums for the literal marked graph weights -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def markedGraphLabelWeight (G : SimpleGraph V) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) (φ : V → ι) : ℂ :=
  graphEdgeProduct G (fun q => (treeEdgeLabelWeight S hSym φ q : ℂ)) *
    ∏ v, a (φ v) ^ k v * star (a (φ v)) ^ ℓ v

def rootedMarkedGraphMessage (G : SimpleGraph V) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) (r : V) (i : ι) : ℂ :=
  ∑ φ : V → ι, if φ r = i then markedGraphLabelWeight G S hSym a k ℓ φ else 0

theorem markedTreeWeight_eq_label_average (G : SimpleGraph V) (S : Profile ι)
    (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) (k ℓ : V → ℕ) :
    markedTreeWeight G S hSym a k ℓ = (∑ φ : V → ι, markedGraphLabelWeight G S hSym a k ℓ φ) /
      Fintype.card ι := rfl

theorem rootedMarkedGraphMessage_sum (G : SimpleGraph V) (S : Profile ι)
    (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) (k ℓ : V → ℕ) (r : V) :
    (∑ i, rootedMarkedGraphMessage G S hSym a k ℓ r i) =
      ∑ φ : V → ι, markedGraphLabelWeight G S hSym a k ℓ φ := by
  classical
  unfold rootedMarkedGraphMessage
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem markedGraphLabelWeight_sum_sup_edge (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) (k' ℓ' : W → ℕ) (φ : V ⊕ W → ι) :
    markedGraphLabelWeight (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)) S hSym a
      (Sum.elim k k') (Sum.elim ℓ ℓ') φ =
      (S (φ (Sum.inr w)) (φ (Sum.inl v)) : ℂ) *
        markedGraphLabelWeight G S hSym a k ℓ (fun u => φ (Sum.inl u)) *
          markedGraphLabelWeight H S hSym a k' ℓ' (fun u => φ (Sum.inr u)) := by
  have hLeft (q : Sym2 V) : treeEdgeLabelWeight S hSym φ (Sym2.map Sum.inl q) =
      treeEdgeLabelWeight S hSym (fun u => φ (Sum.inl u)) q := by
    induction q using Sym2.inductionOn with
    | _ u u' => rfl
  have hRight (q : Sym2 W) : treeEdgeLabelWeight S hSym φ (Sym2.map Sum.inr q) =
      treeEdgeLabelWeight S hSym (fun u => φ (Sum.inr u)) q := by
    induction q using Sym2.inductionOn with
    | _ u u' => rfl
  unfold markedGraphLabelWeight
  rw [graphEdgeProduct_sum_sup_edge]
  simp_rw [hLeft, hRight]
  simp only [treeEdgeLabelWeight_mk, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hSym (φ (Sum.inl v)) (φ (Sum.inr w))]
  ring

theorem weighted_rootedMarkedGraphMessage_sum (G : SimpleGraph V) (S : Profile ι)
    (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) (k ℓ : V → ℕ) (r : V) (b : ι → ℂ) :
    (∑ j, b j * rootedMarkedGraphMessage G S hSym a k ℓ r j) =
      ∑ φ : V → ι, b (φ r) * markedGraphLabelWeight G S hSym a k ℓ φ := by
  classical
  unfold rootedMarkedGraphMessage
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem rootedMarkedGraphMessage_sum_sup_edge (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) (k' ℓ' : W → ℕ) (i : ι) :
    rootedMarkedGraphMessage (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)) S hSym a
      (Sum.elim k k') (Sum.elim ℓ ℓ') (Sum.inr w) i =
      treeMessageStep S (rootedMarkedGraphMessage G S hSym a k ℓ v)
        (rootedMarkedGraphMessage H S hSym a k' ℓ' w) i := by
  classical
  have hSum : rootedMarkedGraphMessage
      (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)) S hSym a
      (Sum.elim k k') (Sum.elim ℓ ℓ') (Sum.inr w) i =
      ∑ p : (V → ι) × (W → ι), if p.2 w = i then
        (S i (p.1 v) : ℂ) * markedGraphLabelWeight G S hSym a k ℓ p.1 *
          markedGraphLabelWeight H S hSym a k' ℓ' p.2 else 0 := by
    unfold rootedMarkedGraphMessage
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W ι)
    intro φ
    change (if φ (Sum.inr w) = i then _ else 0) = (if φ (Sum.inr w) = i then _ else 0)
    by_cases hφ : φ (Sum.inr w) = i
    · rw [if_pos hφ, if_pos hφ, markedGraphLabelWeight_sum_sup_edge, hφ]
      rfl
    · rw [if_neg hφ, if_neg hφ]
  rw [hSum, Fintype.sum_prod_type]
  have hTerm (φ : V → ι) (ψ : W → ι) :
      (if ψ w = i then (S i (φ v) : ℂ) * markedGraphLabelWeight G S hSym a k ℓ φ *
          markedGraphLabelWeight H S hSym a k' ℓ' ψ else 0) =
      ((S i (φ v) : ℂ) * markedGraphLabelWeight G S hSym a k ℓ φ) *
        (if ψ w = i then markedGraphLabelWeight H S hSym a k' ℓ' ψ else 0) := by
    split_ifs <;> ring
  simp_rw [hTerm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← weighted_rootedMarkedGraphMessage_sum G S hSym a k ℓ v (fun j => (S i j : ℂ))]
  rfl

end EllipticLaw.Section5
