module

public import EllipticLaw.Appendix.WeightedCyclePartition

/-!
# Appendix A.1: deletion bounds throughout cycle-weight interpolation

Retain only the terms where the deleted vertex lies in the matching
complement. Positivity makes this a lower bound for every nonnegative choice
of the cycle multipliers, with the same constant throughout interpolation.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem matching_complement_delete_square (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (J I : Finset ι) (i : ι) (hi : i ∈ J) (hI : I ⊆ J.erase i) :
    matchingDeletionScale ρ z ^ 2 * ‖matchingValue S (ρ : ℂ) ((J.erase i) \ I) z‖ ^ 2 ≤
      ‖matchingValue S (ρ : ℂ) (J \ I) z‖ ^ 2 := by
  classical
  have hic : i ∈ J \ I := Finset.mem_sdiff.mpr
    ⟨hi, fun h => Finset.notMem_erase i J (hI h)⟩
  have hset : (J \ I) \ {i} = (J.erase i) \ I := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have h := matching_set_deletion_square_bound S hS hsym hrow ρ hρ hz
    {i} (J \ I) (Finset.singleton_subset_iff.mpr hic)
  simpa only [Finset.card_singleton, mul_one, hset] using h

theorem weightedCyclePartition_delete_vertex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c)
    (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingDeletionScale ρ z ^ 2 * weightedCyclePartition S (ρ : ℂ) z a (J.erase i) ≤
      weightedCyclePartition S (ρ : ℂ) z a J := by
  classical
  unfold weightedCyclePartition
  calc
    _ = ∑ I ∈ (J.erase i).powerset,
        (matchingDeletionScale ρ z ^ 2 * ‖matchingValue S (ρ : ℂ) ((J.erase i) \ I) z‖ ^ 2) *
          weightedActivePartition S a I := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      ring
    _ ≤ ∑ I ∈ (J.erase i).powerset, ‖matchingValue S (ρ : ℂ) (J \ I) z‖ ^ 2 *
        weightedActivePartition S a I := by
      apply Finset.sum_le_sum
      intro I hI
      exact mul_le_mul_of_nonneg_right
        (matching_complement_delete_square S hS hsym hrow ρ hρ hz J I i hi (Finset.mem_powerset.mp hI))
        (weightedActivePartition_nonneg S hS a ha I)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr (Finset.erase_subset i J))
      (fun I _ _ => mul_nonneg (sq_nonneg _) (weightedActivePartition_nonneg S hS a ha I))

theorem weightedCyclePartition_delete_set (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c)
    (K J : Finset ι) (hK : K ⊆ J) :
    matchingDeletionScale ρ z ^ (2 * K.card) * weightedCyclePartition S (ρ : ℂ) z a (J \ K) ≤
      weightedCyclePartition S (ρ : ℂ) z a J := by
  have h := finite_deletion_iterate (weightedCyclePartition S (ρ : ℂ) z a)
    (sq_nonneg (matchingDeletionScale ρ z))
    (weightedCyclePartition_delete_vertex S hS hsym hrow ρ hρ hz a ha) K J hK
  simpa only [← pow_mul] using h

theorem weightedCyclePartition_deletion_ratio (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c)
    (K J : Finset ι) (hK : K ⊆ J) :
    weightedCyclePartition S (ρ : ℂ) z a (J \ K) / weightedCyclePartition S (ρ : ℂ) z a J ≤
      1 / matchingDeletionScale ρ z ^ (2 * K.card) := by
  apply (div_le_div_iff₀ (weightedCyclePartition_pos_off_segment S hS hsym hrow ρ hρ hz a ha J)
    (pow_pos (matchingDeletionScale_pos ρ hz) _)).mpr
  simpa only [one_mul, mul_one, mul_comm] using weightedCyclePartition_delete_set S hS hsym hrow ρ hρ hz a ha K J hK

end EllipticLaw
