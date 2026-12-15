module

public import EllipticLaw.Appendix.MatchingDerivative

/-! # A finite matching partition with individual nonnegative monomer activities

This uses the already constructed matching set and vertex-deletion bijection.
It is the finite combinatorial input for the supported Bethe lower bound.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [LinearOrder ι]

def monomerMatchingWeight (S : Profile ι) (m : ι → ℝ) (J : Finset ι) (M : Finset (ι × ι)) : ℝ :=
  (∏ e ∈ M, S e.1 e.2) * ∏ i ∈ J \ matchingEndpoints M, m i

def monomerMatchingPartition (S : Profile ι) (m : ι → ℝ) (J : Finset ι) : ℝ :=
  ∑ M ∈ matchings J, monomerMatchingWeight S m J M

theorem monomerMatchingPartition_eq_subtype_sum (S : Profile ι) (m : ι → ℝ) (J : Finset ι) :
    monomerMatchingPartition S m J = ∑ M : MatchingsOn J, monomerMatchingWeight S m J M.1 := by
  classical
  exact Finset.sum_subtype (matchings J) (mem_matchings_iff J) (monomerMatchingWeight S m J)

theorem monomerMatchingWeight_empty (S : Profile ι) (m : ι → ℝ) (J : Finset ι) :
    monomerMatchingWeight S m J ∅ = ∏ i ∈ J, m i := by
  simp [monomerMatchingWeight, matchingEndpoints]

theorem monomerMatchingPartition_empty (S : Profile ι) (m : ι → ℝ) :
    monomerMatchingPartition S m ∅ = 1 := by
  simp [monomerMatchingPartition, monomerMatchingWeight_empty]

theorem monomerMatchingPartition_nonneg (S : Profile ι) (m : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hm : ∀ i, 0 ≤ m i) (J : Finset ι) :
    0 ≤ monomerMatchingPartition S m J := by
  apply Finset.sum_nonneg
  intro M _
  exact mul_nonneg (Finset.prod_nonneg (fun e _ => hS e.1 e.2))
    (Finset.prod_nonneg (fun i _ => hm i))

theorem monomerMatchingPartition_monomer_congr (S : Profile ι) (m m' : ι → ℝ) (J : Finset ι)
    (hm : ∀ i ∈ J, m i = m' i) : monomerMatchingPartition S m J = monomerMatchingPartition S m' J := by
  apply Finset.sum_congr rfl
  intro M _
  unfold monomerMatchingWeight
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact hm i (Finset.mem_sdiff.mp hi).1

theorem monomerMatchingPartition_profile_congr (S T : Profile ι) (m : ι → ℝ) (J : Finset ι)
    (hST : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → S i j = T i j) :
    monomerMatchingPartition S m J = monomerMatchingPartition T m J := by
  apply Finset.sum_congr rfl
  intro M hM
  have hMatch := (mem_matchings_iff J M).mp hM
  unfold monomerMatchingWeight
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  exact hST e.1 (hMatch.1 e he).1 e.2 (hMatch.1 e he).2.1 (ne_of_lt (hMatch.1 e he).2.2)

theorem monomerMatchingWeight_insert_unmatched (S : Profile ι) (m : ι → ℝ) (J : Finset ι)
    (i : ι) (hi : i ∉ J) (M : MatchingsOn J) :
    monomerMatchingWeight S m (insert i J) M.1 = m i * monomerMatchingWeight S m J M.1 := by
  classical
  have hiE : i ∉ matchingEndpoints M.1 := fun he => hi (M.property.endpoints_subset he)
  have hSet : (insert i J) \ matchingEndpoints M.1 = insert i (J \ matchingEndpoints M.1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    aesop
  unfold monomerMatchingWeight
  rw [hSet, Finset.prod_insert (by simp [hi])]
  ring

theorem matchingEndpoints_insert_orderedPair (i j : ι) (M : Finset (ι × ι)) :
    matchingEndpoints (insert (orderedPair i j) M) = {i, j} ∪ matchingEndpoints M := by
  classical
  rcases le_total i j with h | h
  · simp [matchingEndpoints, orderedPair, min_eq_left h, max_eq_right h]
  · simp [matchingEndpoints, orderedPair, min_eq_right h, max_eq_left h, Finset.pair_comm]

theorem monomerMatchingWeight_insert_matched (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i : ι) (hi : i ∉ J)
    (j : {j // j ∈ J}) (M : MatchingsOn (J.erase j)) :
    monomerMatchingWeight S m (insert i J) (insert (orderedPair i j) M.1) =
      S i j * monomerMatchingWeight S m (J.erase j) M.1 := by
  classical
  have hNot := orderedPair_not_mem_residual J i hi j M
  have hSet : (insert i J) \ matchingEndpoints (insert (orderedPair i j) M.1) =
      (J.erase j) \ matchingEndpoints M.1 := by
    rw [matchingEndpoints_insert_orderedPair]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    aesop
  unfold monomerMatchingWeight
  rw [Finset.prod_insert hNot, profile_orderedPair S hsym, hSet]
  ring

theorem monomerMatchingPartition_insert (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i : ι) (hi : i ∉ J) :
    monomerMatchingPartition S m (insert i J) = m i * monomerMatchingPartition S m J +
      ∑ j ∈ J, S i j * monomerMatchingPartition S m (J.erase j) := by
  classical
  rw [monomerMatchingPartition_eq_subtype_sum]
  calc
    _ = ∑ d : VertexMatchingData J,
        monomerMatchingWeight S m (insert i J) (encodeVertexMatching J i hi d).1 :=
      ((vertexMatchingEquiv J i hi).sum_comp (fun M => monomerMatchingWeight S m (insert i J) M.1)).symm
    _ = (∑ M : MatchingsOn J, m i * monomerMatchingWeight S m J M.1) +
        ∑ j : {j // j ∈ J}, ∑ M : MatchingsOn (J.erase j),
          S i j * monomerMatchingWeight S m (J.erase j) M.1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      · apply Finset.sum_congr rfl
        intro M _
        exact monomerMatchingWeight_insert_unmatched S m J i hi M
      · apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro M _
        exact monomerMatchingWeight_insert_matched S hsym m J i hi j M
    _ = m i * monomerMatchingPartition S m J +
        ∑ j : {j // j ∈ J}, S i j * monomerMatchingPartition S m (J.erase j) := by
      simp_rw [← Finset.mul_sum, ← monomerMatchingPartition_eq_subtype_sum]
    _ = _ := by rw [← Finset.sum_subtype J (fun _ => Iff.rfl)
      (fun j => S i j * monomerMatchingPartition S m (J.erase j))]

theorem monomerMatchingPartition_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    monomerMatchingPartition S m J = m i * monomerMatchingPartition S m (J.erase i) +
      ∑ j ∈ J.erase i, S i j * monomerMatchingPartition S m ((J.erase i).erase j) := by
  have h := monomerMatchingPartition_insert S hsym m (J.erase i) i (Finset.notMem_erase i J)
  rwa [Finset.insert_erase hi] at h

end EllipticLaw.Section4
