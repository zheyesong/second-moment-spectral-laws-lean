module

public import EllipticLaw.Section4.OrderedAvailableWeights
public import EllipticLaw.Section4.GibbsEnergy

/-! # The compensated weights x_ij/(r_j + delta) in Lemma 4.7 -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compensatedEdgeWeights (P : FiniteLaw (Equiv.Perm ι)) (δ : ℝ) : Profile ι :=
  fun i j => activeEdgeMarginal P i j / (activityProbability P j + δ)

theorem compensatedEdgeWeights_nonneg (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ i j, 0 ≤ compensatedEdgeWeights P δ i j := by
  intro i j
  exact div_nonneg (activeEdgeMarginal_nonneg P i j)
    (by linarith [(activityProbability_mem_unit P j).1])

theorem compensated_selected_weight_pos (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ)
    (σ : Equiv.Perm ι) (hσ : P.mass σ ≠ 0) (i : ι) (hi : i ∈ σ.support) :
    0 < compensatedEdgeWeights P δ i (σ i) := by
  have hp : 0 < P.mass σ := lt_of_le_of_ne (P.nonneg σ) (Ne.symm hσ)
  have hm : P.mass σ ≤ edgeMarginal P i (σ i) := P.mass_le_map_mass (fun τ => τ i) σ
  have hne : i ≠ σ i := Ne.symm (Equiv.Perm.mem_support.mp hi)
  rw [compensatedEdgeWeights, activeEdgeMarginal, if_neg hne]
  exact div_pos (hp.trans_le hm) (by linarith [(activityProbability_mem_unit P (σ i)).1])

theorem permutation_entropy_compensated_prefix_bound (P : FiniteLaw (Equiv.Perm ι))
    {δ : ℝ} (hδ : 0 < δ) (L : List ι) (hL : L.Nodup) (hcover : ∀ i, i ∈ L) :
    P.entropy ≤ (∑ i, Real.binEntropy (activityProbability P i)) +
      ∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then
        Real.log (availableColumnTotal (compensatedEdgeWeights P δ) σ.support (priorImageSet σ L i) i) -
          Real.log (compensatedEdgeWeights P δ i (σ i)) else 0 :=
  permutation_entropy_prefix_bound P (compensatedEdgeWeights P δ) (compensatedEdgeWeights_nonneg P hδ)
    (compensated_selected_weight_pos P hδ) L hL hcover

theorem permutation_mean_active_energy (P : FiniteLaw (Equiv.Perm ι)) (E : Profile ι) :
    (∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then E i (σ i) else 0) =
      ∑ i, ∑ j, activeEdgeMarginal P i j * E i j := by
  have hh := permutation_mean_edge_energy P (fun i j => if i = j then 0 else E i j)
  have hleft (σ : Equiv.Perm ι) :
      (∑ i, if i = σ i then 0 else E i (σ i)) = ∑ i, if i ∈ σ.support then E i (σ i) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.Perm.mem_support]
    by_cases h : σ i = i
    · simp [h]
    · simp only [if_neg (Ne.symm h), if_pos h]
  have hright (i j : ι) : edgeMarginal P i j * (if i = j then 0 else E i j) =
      activeEdgeMarginal P i j * E i j := by
    by_cases h : i = j <;> simp [activeEdgeMarginal, h]
  simp_rw [hleft, hright] at hh
  exact hh

end EllipticLaw.Section4
