module

public import EllipticLaw.Section4.BipartitePerfectMatchings
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # The zero-monomer bipartite partition is the permanent -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem bipartiteProfile_nonzero_ordered_edge (A : Profile ι) (u v : BipartiteVertex ι)
    (huv : u < v) (hA : bipartiteProfile A u v ≠ 0) :
    ∃ i j : ι, (u,v) = (bipartiteLeft i, bipartiteRight j) := by
  induction u using Lex.rec
  induction v using Lex.rec
  rename_i u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact False.elim (hA rfl)
    | inr j => exact ⟨i, j, rfl⟩
  | inr i =>
    cases v with
    | inl j => exact False.elim (Sum.Lex.not_inr_lt_inl huv)
    | inr j => exact False.elim (hA rfl)

theorem nonzero_bipartite_monomer_weight_perfect (A : Profile ι)
    (M : Finset (BipartiteVertex ι × BipartiteVertex ι))
    (hM : IsMatching Finset.univ M)
    (hW : monomerMatchingWeight (bipartiteProfile A) (fun _ => 0) Finset.univ M ≠ 0) :
    IsBipartitePerfectMatching M := by
  have hNZ := mul_ne_zero_iff.mp hW
  refine ⟨hM, ?_, ?_⟩
  · apply Finset.eq_univ_iff_forall.mpr
    intro u
    by_contra hu
    have hIn : u ∈ Finset.univ \ matchingEndpoints M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
    exact hNZ.2 (Finset.prod_eq_zero hIn rfl)
  · intro e he
    have hEdge : bipartiteProfile A e.1 e.2 ≠ 0 := by
      intro hz
      exact hNZ.1 (Finset.prod_eq_zero he hz)
    obtain ⟨i, j, h⟩ := bipartiteProfile_nonzero_ordered_edge A e.1 e.2 (hM.1 e he).2.2 hEdge
    exact ⟨i, j, h⟩

theorem bipartite_permutation_matching_weight (A : Profile ι) (σ : Equiv.Perm ι) :
    monomerMatchingWeight (bipartiteProfile A) (fun _ => 0) Finset.univ (bipartitePermutationEdges σ) =
      ∏ i, A i (σ i) := by
  unfold monomerMatchingWeight
  rw [bipartitePermutationEdges_endpoints, Finset.sdiff_self, Finset.prod_empty, mul_one]
  unfold bipartitePermutationEdges
  rw [Finset.prod_image]
  · rfl
  · intro i _ j _ h
    exact bipartiteLeft_injective (congrArg Prod.fst h)

/-- No sign or support assumptions are required for this finite sum identity. -/
theorem bipartite_monomer_partition_eq_permanent (A : Profile ι) :
    monomerMatchingPartition (bipartiteProfile A) (fun _ => 0) Finset.univ = Matrix.permanent A := by
  classical
  let P := Finset.univ.image (bipartitePermutationEdges (ι := ι))
  have hSub : P ⊆ matchings Finset.univ := by
    intro M hM
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hM
    exact (mem_matchings_iff _ _).mpr (bipartitePermutationEdges_isMatching σ)
  unfold monomerMatchingPartition
  calc
    _ = ∑ M ∈ P, monomerMatchingWeight (bipartiteProfile A) (fun _ => 0) Finset.univ M := by
      apply (Finset.sum_subset hSub ?_).symm
      intro M hM hNot
      by_contra hW
      obtain ⟨σ, hσ⟩ := perfect_bipartite_exists_permutation
        (nonzero_bipartite_monomer_weight_perfect A M ((mem_matchings_iff _ _).mp hM) hW)
      exact hNot (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ⟩)
    _ = ∑ σ : Equiv.Perm ι,
        monomerMatchingWeight (bipartiteProfile A) (fun _ => 0) Finset.univ (bipartitePermutationEdges σ) := by
      exact Finset.sum_image (fun _ _ _ _ h => bipartitePermutationEdges_injective h)
    _ = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact bipartite_permutation_matching_weight A σ
    _ = Matrix.permanent A := by rw [← Matrix.permanent_transpose A]; rfl

end EllipticLaw.Section4
