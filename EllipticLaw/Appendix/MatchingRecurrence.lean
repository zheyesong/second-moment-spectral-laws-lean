module

public import EllipticLaw.Appendix.MatchingVertexEquiv

/-!
# Appendix A.1-A.2: the weighted matching-polynomial deletion recurrence

The new vertex is unmatched, contributing `X`, or matched to one old vertex,
contributing `-tau * s_ij` and deleting those two vertices.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

def matchingTerm (S : Profile ι) (τ : ℂ) (J : Finset ι) (M : Finset (ι × ι)) : Polynomial ℂ :=
  C ((-τ) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * X ^ (J.card - 2 * M.card)

theorem matchingPolynomial_eq_matchingsOn_sum (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    matchingPolynomial S τ J = ∑ M : MatchingsOn J, matchingTerm S τ J M.1 := by
  classical
  exact Finset.sum_subtype (matchings J) (mem_matchings_iff J) (matchingTerm S τ J)

theorem matchingTerm_insert_vertex_unmatched (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (i : ι) (hi : i ∉ J) (M : MatchingsOn J) :
    matchingTerm S τ (insert i J) M.1 = X * matchingTerm S τ J M.1 := by
  unfold matchingTerm
  rw [Finset.card_insert_of_notMem hi]
  have hb := M.property.twice_card_le
  have he : J.card + 1 - 2 * M.1.card = (J.card - 2 * M.1.card) + 1 := by omega
  rw [he, pow_succ]
  ring

theorem profile_orderedPair (S : Profile ι) (hsym : ∀ i j, S i j = S j i) (i j : ι) :
    S (orderedPair i j).1 (orderedPair i j).2 = S i j := by
  rcases le_total i j with h | h
  · simp [orderedPair, min_eq_left h, max_eq_right h]
  · simp [orderedPair, min_eq_right h, max_eq_left h, hsym j i]

theorem matchingTerm_insert_vertex_matched (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∉ J)
    (j : {j // j ∈ J}) (M : MatchingsOn (J.erase j)) :
    matchingTerm S τ (insert i J) (insert (orderedPair i j) M.1) =
      C (-τ * (S i j : ℂ)) * matchingTerm S τ (J.erase j) M.1 := by
  classical
  have hnot := orderedPair_not_mem_residual J i hi j M
  have hb := M.property.twice_card_le
  have hcard : (J.erase j).card = J.card - 1 := Finset.card_erase_of_mem j.property
  unfold matchingTerm
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hnot,
    Finset.prod_insert hnot, profile_orderedPair S hsym]
  have he : J.card + 1 - 2 * (M.1.card + 1) = (J.erase j).card - 2 * M.1.card := by omega
  rw [he, pow_succ]
  simp only [map_mul, map_pow, map_neg]
  ring

/-- The polynomial recurrence used for matching roots, ratios, and deletion. -/
theorem matchingPolynomial_insert (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∉ J) :
    matchingPolynomial S τ (insert i J) = X * matchingPolynomial S τ J -
      C τ * ∑ j ∈ J, C (S i j : ℂ) * matchingPolynomial S τ (J.erase j) := by
  classical
  rw [matchingPolynomial_eq_matchingsOn_sum S τ (insert i J)]
  calc
    _ = ∑ d : VertexMatchingData J,
        matchingTerm S τ (insert i J) (encodeVertexMatching J i hi d).1 :=
      ((vertexMatchingEquiv J i hi).sum_comp (fun M => matchingTerm S τ (insert i J) M.1)).symm
    _ = (∑ M : MatchingsOn J, X * matchingTerm S τ J M.1) +
        ∑ j : {j // j ∈ J}, ∑ M : MatchingsOn (J.erase j),
          C (-τ * (S i j : ℂ)) * matchingTerm S τ (J.erase j) M.1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      · apply Finset.sum_congr rfl
        intro M _
        exact matchingTerm_insert_vertex_unmatched S τ J i hi M
      · apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro M _
        exact matchingTerm_insert_vertex_matched S hsym τ J i hi j M
    _ = X * matchingPolynomial S τ J +
        ∑ j : {j // j ∈ J}, C (-τ * (S i j : ℂ)) * matchingPolynomial S τ (J.erase j) := by
      simp_rw [← Finset.mul_sum, ← matchingPolynomial_eq_matchingsOn_sum]
    _ = _ := by
      rw [← Finset.sum_subtype J (fun _ => Iff.rfl)
        (fun j => C (-τ * (S i j : ℂ)) * matchingPolynomial S τ (J.erase j))]
      simp only [map_mul, map_neg, ← neg_mul, sub_eq_add_neg, mul_assoc, ← Finset.mul_sum]

theorem matchingPolynomial_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingPolynomial S τ J = X * matchingPolynomial S τ (J.erase i) -
      C τ * ∑ j ∈ J.erase i, C (S i j : ℂ) * matchingPolynomial S τ ((J.erase i).erase j) := by
  have h := matchingPolynomial_insert S hsym τ (J.erase i) i (Finset.notMem_erase i J)
  rwa [Finset.insert_erase hi] at h

end EllipticLaw
