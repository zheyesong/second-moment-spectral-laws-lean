module

public import EllipticLaw.Basic

/-!
# Matching polynomials and the partition in (3.2)

An unordered edge is represented exactly once, by an ordered pair `i < j`.
The disjointness condition rules out sharing either endpoint. The partition below
is a concrete finite sum. `Appendix.ReferencePartition` identifies it with the
actual second moment under the reference moment values.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

def IsMatching (J : Finset ι) (M : Finset (ι × ι)) : Prop :=
  (∀ e ∈ M, e.1 ∈ J ∧ e.2 ∈ J ∧ e.1 < e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def matchings (J : Finset ι) : Finset (Finset (ι × ι)) := by
  classical
  exact (J.product J).powerset.filter (IsMatching J)

theorem mem_matchings_iff (J : Finset ι) (M : Finset (ι × ι)) :
    M ∈ matchings J ↔ IsMatching J M := by
  classical
  simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨fun e he => Finset.mem_product.mpr
    ⟨(h.1 e he).1, (h.1 e he).2.1⟩, h⟩⟩

@[simp] theorem empty_mem_matchings (J : Finset ι) : ∅ ∈ matchings J := by
  rw [mem_matchings_iff]
  simp [IsMatching]

@[simp] theorem matchings_empty : matchings (∅ : Finset ι) = {∅} := by
  classical
  ext M
  simp only [mem_matchings_iff, Finset.mem_singleton]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    simpa using (h.1 e he).1
  · rintro rfl
    simp [IsMatching]

/-- The endpoints of distinct matching edges are disjoint. -/
theorem IsMatching.endpoints_pairwiseDisjoint {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) :
    (M : Set (ι × ι)).PairwiseDisjoint (fun e => ({e.1, e.2} : Finset ι)) := by
  intro e he f hf hef
  have h := hM.2 e he f hf hef
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h' | h'
  · exact h.1 h'
  · exact h.2.1 h'
  · exact h.2.2.1 h'
  · exact h.2.2.2 h'

/-- In particular the natural subtraction in the exponent of `m_J^τ` is exact. -/
theorem IsMatching.twice_card_le {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : 2 * M.card ≤ J.card := by
  have hsub : M.biUnion (fun e => ({e.1, e.2} : Finset ι)) ⊆ J := by
    intro x hx
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (hM.1 e he).1
    · exact (hM.1 e he).2.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hM.endpoints_pairwiseDisjoint] at hcard
  have he : (∑ e ∈ M, ({e.1, e.2} : Finset ι).card) = 2 * M.card := by
    calc
      _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e he =>
        Finset.card_pair (ne_of_lt (hM.1 e he).2.2))
      _ = _ := by simp [mul_comm]
  rwa [he] at hcard

/-- The polynomial `m_J^τ` immediately before Proposition 3.1. -/
def matchingPolynomial (S : Profile ι) (τ : ℂ) (J : Finset ι) : Polynomial ℂ :=
  ∑ M ∈ matchings J,
    C ((-τ) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * X ^ (J.card - 2 * M.card)

theorem matchingPolynomial_natDegree_le (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).natDegree ≤ J.card := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro M _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem matchingPolynomial_top_coeff (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).coeff J.card = 1 := by
  classical
  unfold matchingPolynomial
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro M hM hne
    have hcard : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hbound := ((mem_matchings_iff J M).mp hM).twice_card_le
    have hdeg : J.card ≠ J.card - 2 * M.card := by omega
    simp only [Polynomial.coeff_C_mul_X_pow, ite_eq_right hdeg]
  · simp

theorem matchingPolynomial_monic (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one J.card
    (matchingPolynomial_natDegree_le S τ J) (matchingPolynomial_top_coeff S τ J)

theorem matchingPolynomial_natDegree (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).natDegree = J.card := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (matchingPolynomial_natDegree_le S τ J)
  rw [matchingPolynomial_top_coeff]
  exact one_ne_zero

@[simp] theorem matchingPolynomial_empty (S : Profile ι) (τ : ℂ) :
    matchingPolynomial S τ ∅ = 1 := by
  simp [matchingPolynomial]

theorem matchingPolynomial_zero (S : Profile ι) (J : Finset ι) :
    matchingPolynomial S 0 J = X ^ J.card := by
  classical
  unfold matchingPolynomial
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro M _ hM
    have hcard : M.card ≠ 0 := by simpa using hM
    simp [zero_pow hcard]
  · simp

/-- Matching polynomials do not use the diagonal; this justifies the repair in A.2. -/
theorem matchingPolynomial_congr_offDiag {S T : Profile ι}
    (h : ∀ i j, i ≠ j → S i j = T i j) (τ : ℂ) (J : Finset ι) :
    matchingPolynomial S τ J = matchingPolynomial T τ J := by
  classical
  apply Finset.sum_congr rfl
  intro M hM
  have hm := (mem_matchings_iff J M).mp hM
  congr 2
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  rw [h e.1 e.2 (ne_of_lt (hm.1 e he).2.2)]

def permanentOn (S : Profile ι) (I : Finset ι) : ℝ :=
  Matrix.permanent (fun i j : {i // i ∈ I} => S i j)

@[simp] theorem permanentOn_empty (S : Profile ι) : permanentOn S ∅ = 1 := by
  simp [permanentOn, Matrix.permanent]

theorem permanentOn_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) (I : Finset ι) :
    0 ≤ permanentOn S I := by
  exact Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg (fun i _ => hS (σ i) i))

theorem permanentOn_mono {S T : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (hST : ∀ i j, S i j ≤ T i j) (I : Finset ι) : permanentOn S I ≤ permanentOn T I := by
  apply Finset.sum_le_sum
  intro σ _
  exact Finset.prod_le_prod₀ (fun i _ => hS (σ i) i) (fun i _ => hST (σ i) i)

variable [Fintype ι]

/-- Right hand side of (3.2). No Gaussian identity is presumed by this definition. -/
def matchingPartition (S : Profile ι) (τ z : ℂ) : ℝ :=
  ∑ I ∈ Finset.univ.powerset,
    permanentOn S I * ‖(matchingPolynomial S τ (Finset.univ \ I)).eval z‖ ^ 2

theorem matchingPartition_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) (τ z : ℂ) :
    0 ≤ matchingPartition S τ z := by
  exact Finset.sum_nonneg (fun I _ => mul_nonneg (permanentOn_nonneg hS I) (sq_nonneg _))

/-- The single full-matching-complement term used outside the ellipse in A.2. -/
theorem matching_full_term_le_partition {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) :
    ‖(matchingPolynomial S τ Finset.univ).eval z‖ ^ 2 ≤ matchingPartition S τ z := by
  classical
  have h := Finset.single_le_sum
    (s := Finset.univ.powerset)
    (f := fun I => permanentOn S I *
      ‖(matchingPolynomial S τ (Finset.univ \ I)).eval z‖ ^ 2)
    (fun I _ => mul_nonneg (permanentOn_nonneg hS I) (sq_nonneg _))
    (by simp : (∅ : Finset ι) ∈ Finset.univ.powerset)
  simpa [matchingPartition] using h

theorem matchingPartition_pos_of_full_ne_zero {S : Profile ι}
    (hS : ∀ i j, 0 ≤ S i j) {τ z : ℂ}
    (hz : (matchingPolynomial S τ Finset.univ).eval z ≠ 0) :
    0 < matchingPartition S τ z := by
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (matching_full_term_le_partition hS τ z)

/-- Adding a nonnegative diagonal can only increase the matching partition. -/
theorem matchingPartition_mono_diagonal {S T : Profile ι}
    (hS : ∀ i j, 0 ≤ S i j) (hST : ∀ i j, S i j ≤ T i j)
    (hoff : ∀ i j, i ≠ j → S i j = T i j) (τ z : ℂ) :
    matchingPartition S τ z ≤ matchingPartition T τ z := by
  classical
  apply Finset.sum_le_sum
  intro I _
  rw [matchingPolynomial_congr_offDiag hoff]
  exact mul_le_mul_of_nonneg_right (permanentOn_mono hS hST I) (sq_nonneg _)

end EllipticLaw
