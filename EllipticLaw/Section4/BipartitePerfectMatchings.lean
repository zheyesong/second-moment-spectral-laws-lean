module

public import EllipticLaw.Section4.BipartiteMatchingSystem
public import EllipticLaw.Appendix.MatchingInvolutions

/-! # Perfect bipartite matchings and permutations -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem bipartiteLeft_injective : Function.Injective (bipartiteLeft (ι := ι)) := by
  intro i j h
  simpa [bipartiteLeft] using h

theorem bipartiteRight_injective : Function.Injective (bipartiteRight (ι := ι)) := by
  intro i j h
  simpa [bipartiteRight] using h

theorem bipartiteLeft_ne_right (i j : ι) : bipartiteLeft i ≠ bipartiteRight j := by
  simp [bipartiteLeft, bipartiteRight]

theorem bipartiteLeft_lt_right (i j : ι) : bipartiteLeft i < bipartiteRight j :=
  Sum.Lex.inl_lt_inr i j

def bipartitePermutationEdges (σ : Equiv.Perm ι) : Finset (BipartiteVertex ι × BipartiteVertex ι) :=
  Finset.univ.image (fun i => (bipartiteLeft i, bipartiteRight (σ i)))

def IsBipartitePerfectMatching (M : Finset (BipartiteVertex ι × BipartiteVertex ι)) : Prop :=
  IsMatching Finset.univ M ∧ matchingEndpoints M = Finset.univ ∧
    ∀ e ∈ M, ∃ i j : ι, e = (bipartiteLeft i, bipartiteRight j)

theorem bipartitePermutationEdges_isMatching (σ : Equiv.Perm ι) :
    IsMatching Finset.univ (bipartitePermutationEdges σ) := by
  constructor
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, bipartiteLeft_lt_right i (σ i)⟩
  · intro e he f hf hef
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    have hij : i ≠ j := fun h => hef (by rw [h])
    refine ⟨?_, bipartiteLeft_ne_right i (σ j), (bipartiteLeft_ne_right j (σ i)).symm, ?_⟩
    · exact fun h => hij (bipartiteLeft_injective h)
    · exact fun h => hij (σ.injective (bipartiteRight_injective h))

theorem bipartitePermutationEdges_endpoints (σ : Equiv.Perm ι) :
    matchingEndpoints (bipartitePermutationEdges σ) = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro u
  induction u using Lex.rec
  rename_i u
  cases u with
  | inl i =>
    apply Finset.mem_biUnion.mpr
    exact ⟨(bipartiteLeft i, bipartiteRight (σ i)),
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simp [bipartiteLeft]⟩
  | inr j =>
    apply Finset.mem_biUnion.mpr
    exact ⟨(bipartiteLeft (σ.symm j), bipartiteRight j),
      Finset.mem_image.mpr ⟨σ.symm j, Finset.mem_univ _, by simp⟩, by simp [bipartiteRight]⟩

theorem bipartitePermutationEdges_perfect (σ : Equiv.Perm ι) :
    IsBipartitePerfectMatching (bipartitePermutationEdges σ) := by
  refine ⟨bipartitePermutationEdges_isMatching σ, bipartitePermutationEdges_endpoints σ, ?_⟩
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact ⟨i, σ i, rfl⟩

theorem perfect_bipartite_row_exists {M : Finset (BipartiteVertex ι × BipartiteVertex ι)}
    (hM : IsBipartitePerfectMatching M) (i : ι) :
    ∃ j, (bipartiteLeft i, bipartiteRight j) ∈ M := by
  have hEnd : bipartiteLeft i ∈ matchingEndpoints M := by rw [hM.2.1]; exact Finset.mem_univ _
  obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hEnd
  obtain ⟨k, j, rfl⟩ := hM.2.2 e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with hi | hi
  · have hki := bipartiteLeft_injective hi
    exact ⟨j, hki ▸ he⟩
  · exact False.elim (bipartiteLeft_ne_right i j hi)

theorem perfect_bipartite_row_unique {M : Finset (BipartiteVertex ι × BipartiteVertex ι)}
    (hM : IsBipartitePerfectMatching M) {i j k : ι}
    (hj : (bipartiteLeft i, bipartiteRight j) ∈ M)
    (hk : (bipartiteLeft i, bipartiteRight k) ∈ M) : j = k :=
  bipartiteRight_injective (hM.1.relation_unique (Or.inl hj) (Or.inl hk))

theorem perfect_bipartite_exists_permutation {M : Finset (BipartiteVertex ι × BipartiteVertex ι)}
    (hM : IsBipartitePerfectMatching M) : ∃ σ : Equiv.Perm ι, bipartitePermutationEdges σ = M := by
  choose f hf using perfect_bipartite_row_exists hM
  have hInj : Function.Injective f := by
    intro i k h
    have hRel : matchingRelation M (bipartiteRight (f i)) (bipartiteLeft k) := by
      exact Or.inr (h ▸ hf k)
    exact bipartiteLeft_injective (hM.1.relation_unique (Or.inr (hf i)) hRel)
  let σ : Equiv.Perm ι := Equiv.ofBijective f ⟨hInj, Finite.surjective_of_injective hInj⟩
  refine ⟨σ, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hf i
  · intro he
    obtain ⟨i, j, rfl⟩ := hM.2.2 e he
    have hfj : f i = j := perfect_bipartite_row_unique hM (hf i) he
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by change (_, bipartiteRight (f i)) = _; rw [hfj]⟩

theorem bipartitePermutationEdges_injective : Function.Injective (bipartitePermutationEdges (ι := ι)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have he : (bipartiteLeft i, bipartiteRight (σ i)) ∈ bipartitePermutationEdges τ := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
  have hki : k = i := bipartiteLeft_injective (congrArg Prod.fst hk)
  subst k
  exact (bipartiteRight_injective (congrArg Prod.snd hk)).symm

end EllipticLaw.Section4
