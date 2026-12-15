module

public import EllipticLaw.Appendix.MatchingRecurrence

/-! # Vertex-deletion derivative identity for weighted matching polynomials

Differentiation marks an unmatched vertex. This identity connects the proved
finite deletion ratios with the Cauchy transform of the matching-root measure.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

def matchingEndpoints (M : Finset (ι × ι)) : Finset ι :=
  M.biUnion (fun e => {e.1, e.2})

theorem IsMatching.endpoints_subset {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : matchingEndpoints M ⊆ J := by
  intro i hi
  obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact (hM.1 e he).1
  · exact (hM.1 e he).2.1

theorem IsMatching.endpoints_card {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : (matchingEndpoints M).card = 2 * M.card := by
  unfold matchingEndpoints
  rw [Finset.card_biUnion hM.endpoints_pairwiseDisjoint]
  calc
    _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e he =>
      Finset.card_pair (ne_of_lt (hM.1 e he).2.2))
    _ = _ := by simp [mul_comm]

theorem IsMatching.unmatched_vertices_card {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : (J \ matchingEndpoints M).card = J.card - 2 * M.card := by
  rw [Finset.card_sdiff_of_subset hM.endpoints_subset, hM.endpoints_card]

theorem mem_matchingEndpoints_iff (M : Finset (ι × ι)) (i : ι) :
    i ∈ matchingEndpoints M ↔ ∃ j, matchingRelation M i j := by
  constructor
  · intro hi
    obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨e.2, Or.inl he⟩
    · exact ⟨e.1, Or.inr he⟩
  · rintro ⟨j, h | h⟩
    · exact Finset.mem_biUnion.mpr ⟨(i, j), h, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨(j, i), h, by simp⟩

theorem isMatching_erase_iff (J : Finset ι) (M : Finset (ι × ι)) (i : ι) :
    IsMatching (J.erase i) M ↔ IsMatching J M ∧ i ∉ matchingEndpoints M := by
  constructor
  · intro hM
    refine ⟨hM.mono_vertices (Finset.erase_subset i J), ?_⟩
    rw [mem_matchingEndpoints_iff]
    exact hM.unmatched_of_not_mem (Finset.notMem_erase i J)
  · rintro ⟨hM, hi⟩
    apply hM.erase_unmatched_vertex
    rwa [← mem_matchingEndpoints_iff]

theorem matchings_erase_eq_filter (J : Finset ι) (i : ι) :
    matchings (J.erase i) = (matchings J).filter (fun M => i ∉ matchingEndpoints M) := by
  classical
  ext M
  simp only [mem_matchings_iff, Finset.mem_filter, isMatching_erase_iff]

def matchingUnmatchedTerm (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (M : Finset (ι × ι)) : Polynomial ℂ :=
  C ((-τ) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * X ^ (J.card - 2 * M.card - 1)

theorem matchingTerm_erase_eq_unmatchedTerm (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (M : Finset (ι × ι)) {i : ι} (hi : i ∈ J) :
    matchingTerm S τ (J.erase i) M = matchingUnmatchedTerm S τ J M := by
  unfold matchingTerm matchingUnmatchedTerm
  rw [Finset.card_erase_of_mem hi]
  have he : J.card - 1 - 2 * M.card = J.card - 2 * M.card - 1 := by omega
  rw [he]

omit [LinearOrder ι] in
theorem matchingTerm_derivative (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (M : Finset (ι × ι)) :
    (matchingTerm S τ J M).derivative =
      C ((J.card - 2 * M.card : ℕ) : ℂ) * matchingUnmatchedTerm S τ J M := by
  unfold matchingTerm matchingUnmatchedTerm
  rw [derivative_C_mul_X_pow, map_mul]
  ring

theorem matchingTerm_derivative_eq_vertex_sum (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (M : Finset (ι × ι)) (hM : IsMatching J M) :
    (matchingTerm S τ J M).derivative =
      ∑ i ∈ J, if i ∉ matchingEndpoints M then matchingTerm S τ (J.erase i) M else 0 := by
  classical
  rw [matchingTerm_derivative]
  symm
  calc
    _ = ∑ i ∈ J, if i ∉ matchingEndpoints M then matchingUnmatchedTerm S τ J M else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp only [matchingTerm_erase_eq_unmatchedTerm S τ J M hi]
    _ = ∑ _i ∈ J \ matchingEndpoints M, matchingUnmatchedTerm S τ J M := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    _ = _ := by
      rw [Finset.sum_const, hM.unmatched_vertices_card, nsmul_eq_mul, C_eq_natCast]

theorem matchingPolynomial_derivative (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).derivative = ∑ i ∈ J, matchingPolynomial S τ (J.erase i) := by
  classical
  rw [matchingPolynomial, derivative_sum]
  calc
    _ = ∑ M ∈ matchings J, ∑ i ∈ J,
        if i ∉ matchingEndpoints M then matchingTerm S τ (J.erase i) M else 0 := by
      apply Finset.sum_congr rfl
      intro M hM
      exact matchingTerm_derivative_eq_vertex_sum S τ J M ((mem_matchings_iff J M).mp hM)
    _ = ∑ i ∈ J, ∑ M ∈ matchings J,
        if i ∉ matchingEndpoints M then matchingTerm S τ (J.erase i) M else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [matchingPolynomial, matchings_erase_eq_filter, Finset.sum_filter]
      rfl

end EllipticLaw
