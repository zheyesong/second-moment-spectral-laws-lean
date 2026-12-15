module

public import EllipticLaw.Appendix.MatchingRootMeasure
public import Mathlib.Algebra.Polynomial.Reverse

/-! # Reciprocal matching polynomials

The constant term is one. Vertex deletion gives a recurrence with an explicit
factor `X^2`, suitable for coefficient-by-coefficient root-moment estimates.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

def matchingReciprocalTerm (S : Profile ι) (τ : ℂ) (M : Finset (ι × ι)) : Polynomial ℂ :=
  C ((-τ) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * X ^ (2 * M.card)

def matchingReciprocalPolynomial (S : Profile ι) (τ : ℂ) (J : Finset ι) : Polynomial ℂ :=
  ∑ M ∈ matchings J, matchingReciprocalTerm S τ M

theorem matchingReciprocalPolynomial_eq_reverse (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    matchingReciprocalPolynomial S τ J = (matchingPolynomial S τ J).reverse := by
  classical
  ext n
  rw [Polynomial.reverse, matchingPolynomial_natDegree, Polynomial.coeff_reflect]
  simp only [matchingReciprocalPolynomial, matchingPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro M hM
  have hb := ((mem_matchings_iff J M).mp hM).twice_card_le
  simp only [matchingReciprocalTerm, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n = 2 * M.card
  · subst n
    rw [Polynomial.revAt_le hb]
    simp
  · have he : Polynomial.revAt J.card n ≠ J.card - 2 * M.card := by
      intro h
      have hh := congrArg (Polynomial.revAt J.card) h
      rw [Polynomial.revAt_invol, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hb] at hh
      exact hn hh
    simp only [ite_eq_right hn, ite_eq_right he]

@[simp] theorem matchingReciprocalPolynomial_constantCoeff (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingReciprocalPolynomial S τ J).coeff 0 = 1 := by
  rw [matchingReciprocalPolynomial_eq_reverse, Polynomial.coeff_zero_reverse,
    (matchingPolynomial_monic S τ J).leadingCoeff]

@[simp] theorem matchingReciprocalPolynomial_empty (S : Profile ι) (τ : ℂ) :
    matchingReciprocalPolynomial S τ ∅ = 1 := by
  simp [matchingReciprocalPolynomial, matchingReciprocalTerm]

theorem matchingReciprocalPolynomial_eq_matchingsOn_sum (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    matchingReciprocalPolynomial S τ J = ∑ M : MatchingsOn J, matchingReciprocalTerm S τ M.1 := by
  classical
  exact Finset.sum_subtype (matchings J) (mem_matchings_iff J) (matchingReciprocalTerm S τ)

theorem matchingReciprocalTerm_insert_matched (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∉ J)
    (j : {j // j ∈ J}) (M : MatchingsOn (J.erase j)) :
    matchingReciprocalTerm S τ (insert (orderedPair i j) M.1) =
      C (-τ * (S i j : ℂ)) * X ^ 2 * matchingReciprocalTerm S τ M.1 := by
  classical
  have hnot := orderedPair_not_mem_residual J i hi j M
  unfold matchingReciprocalTerm
  rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot, profile_orderedPair S hsym]
  have he : 2 * (M.1.card + 1) = 2 * M.1.card + 2 := by omega
  rw [he, pow_succ, pow_add]
  simp only [map_mul, map_neg, map_pow]
  ring

theorem matchingReciprocalPolynomial_insert (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∉ J) :
    matchingReciprocalPolynomial S τ (insert i J) = matchingReciprocalPolynomial S τ J -
      C τ * X ^ 2 * ∑ j ∈ J, C (S i j : ℂ) * matchingReciprocalPolynomial S τ (J.erase j) := by
  classical
  rw [matchingReciprocalPolynomial_eq_matchingsOn_sum S τ (insert i J)]
  calc
    _ = ∑ d : VertexMatchingData J,
        matchingReciprocalTerm S τ (encodeVertexMatching J i hi d).1 :=
      ((vertexMatchingEquiv J i hi).sum_comp (fun M => matchingReciprocalTerm S τ M.1)).symm
    _ = (∑ M : MatchingsOn J, matchingReciprocalTerm S τ M.1) +
        ∑ j : {j // j ∈ J}, ∑ M : MatchingsOn (J.erase j),
          C (-τ * (S i j : ℂ)) * X ^ 2 * matchingReciprocalTerm S τ M.1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro M _
      exact matchingReciprocalTerm_insert_matched S hsym τ J i hi j M
    _ = matchingReciprocalPolynomial S τ J +
        ∑ j : {j // j ∈ J}, C (-τ * (S i j : ℂ)) * X ^ 2 *
          matchingReciprocalPolynomial S τ (J.erase j) := by
      simp_rw [← Finset.mul_sum, ← matchingReciprocalPolynomial_eq_matchingsOn_sum]
    _ = _ := by
      rw [← Finset.sum_subtype J (fun _ => Iff.rfl)
        (fun j => C (-τ * (S i j : ℂ)) * X ^ 2 * matchingReciprocalPolynomial S τ (J.erase j))]
      simp only [map_mul, map_neg, sub_eq_add_neg]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem matchingReciprocalPolynomial_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingReciprocalPolynomial S τ J = matchingReciprocalPolynomial S τ (J.erase i) -
      C τ * X ^ 2 * ∑ j ∈ J.erase i, C (S i j : ℂ) *
        matchingReciprocalPolynomial S τ ((J.erase i).erase j) := by
  have hh := matchingReciprocalPolynomial_insert S hsym τ (J.erase i) i (Finset.notMem_erase i J)
  rwa [Finset.insert_erase hi] at hh

end EllipticLaw
