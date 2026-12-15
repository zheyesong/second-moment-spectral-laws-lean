module

public import EllipticLaw.Section5.RealTreeLabelSums

/-! # A root-conditioned kernel average preserves uniform envelope-product errors -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

theorem weighted_root_sum_error (G : SimpleGraph V) (K : Profile ι)
    (hK : ∀ i j, 0 ≤ K i j) (hSym : ∀ i j, K i j = K j i) (b : ι → ℝ)
    (r : V) (i : ι) (hRoot : realRootedTreeSum G K hSym r i = 1) {c ε : ℝ}
    (hε : 0 ≤ ε)
    (hNear : ∀ φ : V → ι, φ r = i → graphKernelLabelProduct G K hSym φ ≠ 0 →
      |graphEnvelopeProduct G (fun v => b (φ v)) - c| ≤ ε) :
    |realRootedTreeSum G (weightedKernelProfile K b) (weightedKernelProfile_symmetric K hSym b) r i - c| ≤ ε := by
  classical
  let p := fun φ : V → ι => graphKernelLabelProduct G K hSym φ
  let E := fun φ : V → ι => graphEnvelopeProduct G (fun v => b (φ v))
  have hFactor (φ : V → ι) : graphKernelLabelProduct G (weightedKernelProfile K b)
      (weightedKernelProfile_symmetric K hSym b) φ = p φ * E φ :=
    weighted_graph_label_product G K hSym b φ
  have hSum : (∑ φ : V → ι, if φ r = i then p φ else 0) = 1 := hRoot
  have hEq : realRootedTreeSum G (weightedKernelProfile K b) (weightedKernelProfile_symmetric K hSym b) r i - c =
      ∑ φ : V → ι, if φ r = i then p φ * (E φ - c) else 0 := by
    simp only [realRootedTreeSum, hFactor]
    have hC : c = (∑ φ : V → ι, if φ r = i then p φ else 0) * c := by rw [hSum, one_mul]
    conv_lhs => rhs; rw [hC]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro φ _
    split_ifs <;> ring
  rw [hEq]
  calc
    _ ≤ ∑ φ : V → ι, |if φ r = i then p φ * (E φ - c) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ φ : V → ι, (if φ r = i then p φ else 0) * ε := by
      apply Finset.sum_le_sum
      intro φ _
      by_cases hφ : φ r = i
      · have hNonneg : 0 ≤ p φ := graphKernelLabelProduct_nonneg G K hK hSym φ
        simp only [if_pos hφ, abs_mul, abs_of_nonneg hNonneg]
        by_cases hp : p φ = 0
        · simp [hp]
        · exact mul_le_mul_of_nonneg_left (hNear φ hφ hp) (graphKernelLabelProduct_nonneg G K hK hSym φ)
      · simp only [if_neg hφ, abs_zero, zero_mul, le_refl]
    _ = ε := by rw [← Finset.sum_mul, hSum, one_mul]

theorem weighted_root_sum_bound (G : SimpleGraph V) (hTree : G.IsTree) (K : Profile ι)
    (hK : ∀ i j, 0 ≤ K i j) (hSym : ∀ i j, K i j = K j i)
    (hRows : ∀ i, (∑ j, K i j) = 1) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ i, b i ≤ B) (r : V) (i : ι) :
    |realRootedTreeSum G (weightedKernelProfile K b) (weightedKernelProfile_symmetric K hSym b) r i| ≤
      B ^ (2 * Nat.card G.edgeSet) := by
  simpa only [sub_zero] using weighted_root_sum_error G K hK hSym b r i
    (real_stochastic_tree_root_sum G hTree K hSym hRows r i) (pow_nonneg hB _)
    (c := 0) (fun φ _ _ => by
      rw [sub_zero, abs_of_nonneg (graphEnvelopeProduct_nonneg G _ (fun v => hb _))]
      exact graphEnvelopeProduct_bound G _ (fun v => hb _) (fun v => hbB _))

end EllipticLaw.Section5
