module

public import EllipticLaw.Section5.StochasticTreeMarginals
public import EllipticLaw.Section5.WeightedKernelProfiles

/-! # Factoring weighted graph sums into a kernel and a continuous envelope product -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

def graphEnvelopeEdge (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun v w => f v * f w, fun _ _ => mul_comm _ _⟩

def graphEnvelopeProduct (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  graphEdgeProduct G (graphEnvelopeEdge f)

theorem graphEnvelopeProduct_continuous (G : SimpleGraph V) : Continuous (graphEnvelopeProduct G) := by
  classical
  unfold graphEnvelopeProduct graphEdgeProduct
  apply continuous_finset_prod
  intro q _
  induction q using Sym2.inductionOn with
  | _ v w => exact (continuous_apply v).mul (continuous_apply w)

theorem graphEnvelopeProduct_const (G : SimpleGraph V) (c : ℝ) :
    graphEnvelopeProduct G (fun _ => c) = c ^ (2 * Nat.card G.edgeSet) := by
  classical
  have hEdge (q : Sym2 V) : graphEnvelopeEdge (fun _ : V => c) q = c ^ 2 := by
    induction q using Sym2.inductionOn with
    | _ v w => simp only [graphEnvelopeEdge, Sym2.lift_mk, pow_two]
  simp only [graphEnvelopeProduct, graphEdgeProduct, hEdge, Finset.prod_const, ← pow_mul, SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]

theorem graphEnvelopeProduct_nonneg (G : SimpleGraph V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    0 ≤ graphEnvelopeProduct G f := by
  classical
  apply Finset.prod_nonneg
  intro q _
  induction q using Sym2.inductionOn with
  | _ v w => exact mul_nonneg (hf v) (hf w)

theorem graphEnvelopeProduct_bound (G : SimpleGraph V) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) {B : ℝ} (hfB : ∀ v, f v ≤ B) :
    graphEnvelopeProduct G f ≤ B ^ (2 * Nat.card G.edgeSet) := by
  classical
  rw [← graphEnvelopeProduct_const G B]
  apply Finset.prod_le_prod₀
  · intro q _
    induction q using Sym2.inductionOn with
    | _ v w => exact mul_nonneg (hf v) (hf w)
  · intro q _
    induction q using Sym2.inductionOn with
    | _ v w => exact mul_le_mul (hfB v) (hfB w) (hf w) ((hf v).trans (hfB v))

theorem weighted_graph_label_product (G : SimpleGraph V) (K : Profile ι)
    (hSym : ∀ i j, K i j = K j i) (b : ι → ℝ) (φ : V → ι) :
    graphEdgeProduct G (treeEdgeLabelWeight (weightedKernelProfile K b)
      (weightedKernelProfile_symmetric K hSym b) φ) =
      graphEdgeProduct G (treeEdgeLabelWeight K hSym φ) * graphEnvelopeProduct G (fun v => b (φ v)) := by
  classical
  unfold graphEnvelopeProduct graphEdgeProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  induction q using Sym2.inductionOn with
  | _ v w => change b (φ v) * b (φ w) * K (φ v) (φ w) = K (φ v) (φ w) * (b (φ v) * b (φ w)); ring

end EllipticLaw.Section5
