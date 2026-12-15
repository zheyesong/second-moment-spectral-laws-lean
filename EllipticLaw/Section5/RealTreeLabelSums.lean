module

public import EllipticLaw.Section5.GraphEnvelopeProducts
public import EllipticLaw.Section5.CyclicGraphLocality
public import EllipticLaw.Section5.WeightedPeriodicBandProfiles

/-! # Real root-conditioned tree sums and the support of their band labels -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

def graphKernelLabelProduct (G : SimpleGraph V) (K : Profile ι)
    (hSym : ∀ i j, K i j = K j i) (φ : V → ι) : ℝ :=
  graphEdgeProduct G (treeEdgeLabelWeight K hSym φ)

def realRootedTreeSum (G : SimpleGraph V) (K : Profile ι)
    (hSym : ∀ i j, K i j = K j i) (r : V) (i : ι) : ℝ :=
  ∑ φ : V → ι, if φ r = i then graphKernelLabelProduct G K hSym φ else 0

theorem realRootedTreeSum_complex (G : SimpleGraph V) (K : Profile ι)
    (hSym : ∀ i j, K i j = K j i) (r : V) (i : ι) :
    (realRootedTreeSum G K hSym r i : ℂ) =
      rootedMarkedGraphMessage G K hSym (fun _ => 1) (fun _ => 0) (fun _ => 0) r i := by
  classical
  simp only [realRootedTreeSum, rootedMarkedGraphMessage, markedGraphLabelWeight,
    graphKernelLabelProduct, graphEdgeProduct, pow_zero, mul_one, Finset.prod_const_one,
    Complex.ofReal_sum, Complex.ofReal_prod, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero]

theorem real_stochastic_tree_root_sum (G : SimpleGraph V) (hTree : G.IsTree)
    (K : Profile ι) (hSym : ∀ i j, K i j = K j i)
    (hRows : ∀ i, (∑ j, K i j) = 1) (r : V) (i : ι) :
    realRootedTreeSum G K hSym r i = 1 := by
  apply Complex.ofReal_injective
  rw [realRootedTreeSum_complex, stochastic_tree_root_message G hTree r K hSym hRows i,
    Complex.ofReal_one]

theorem graphKernelLabelProduct_nonneg (G : SimpleGraph V) (K : Profile ι)
    (hK : ∀ i j, 0 ≤ K i j) (hSym : ∀ i j, K i j = K j i) (φ : V → ι) :
    0 ≤ graphKernelLabelProduct G K hSym φ := by
  classical
  apply Finset.prod_nonneg
  intro q _
  induction q using Sym2.inductionOn with
  | _ v w => exact hK _ _

theorem band_graph_positive_labels_local (G : SimpleGraph V) (hG : G.Connected)
    {n W : ℕ} (φ : V → Fin (n + 1))
    (hPos : graphKernelLabelProduct G (periodicBandKernel n W) (periodicBandKernel_symmetric n W) φ ≠ 0)
    (r v : V) : cyclicStepDistance n (φ v - φ r) ≤ Fintype.card V * W := by
  classical
  apply cyclic_connected_labels_distance hG φ _ r v
  intro u w huw
  have hMem : s(u, w) ∈ G.edgeFinset := by simpa using huw
  have hNe : periodicBandKernel n W (φ u) (φ w) ≠ 0 := by
    exact (Finset.prod_ne_zero_iff.mp hPos) _ hMem
  have hBand : φ w - φ u ∈ periodicBandSupport n (W + 1) := by
    by_contra hNot
    exact hNe (by simp [periodicBandKernel, hNot])
  exact (periodicBandSupport_distance_all n W _).mp hBand

end EllipticLaw.Section5
