module

public import EllipticLaw.Appendix.WeightedPartitionSharpDeletion
public import EllipticLaw.Appendix.MarkedCyclePartition

/-! # Specified-cycle inclusion with the exact focal-distance coefficient -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem cycle_inclusion_distance_ratio_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c)
    (J : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hJ : c.support ⊆ J) :
    markedCyclePartition S (ρ : ℂ) z a J c / weightedCyclePartition S (ρ : ℂ) z a J ≤
      (a c * permutationActivity S c.support c) / Metric.infDist z (focalSegment ρ) ^ (2 * c.support.card) := by
  rw [markedCyclePartition_ratio S (ρ : ℂ) z a J c hc hJ]
  have h := mul_le_mul_of_nonneg_left
    (weightedCyclePartition_distance_deletion_ratio S hS hsym hrow ρ hρ hz a ha c.support J hJ)
    (mul_nonneg (ha c) (permutationActivity_nonneg S hS c.support c))
  simpa only [mul_one_div] using h

end EllipticLaw
