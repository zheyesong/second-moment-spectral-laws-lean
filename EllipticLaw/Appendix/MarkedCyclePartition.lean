module

public import EllipticLaw.Appendix.CycleInsertion
public import EllipticLaw.Appendix.SubsetRemoval
public import EllipticLaw.Appendix.WeightedPartitionDeletion

/-!
# Appendix A.1: specified-cycle inclusion weights

Marking a prescribed cycle factors out its activity and deletes its vertices
from the remaining partition. The uniform deletion estimate therefore bounds
its normalized inclusion weight throughout interpolation.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem markedActivePartition_eq_indicator_sum (S : Profile ι) (a : Equiv.Perm ι → ℝ)
    (I : Finset ι) (c : Equiv.Perm ι) :
    markedActivePartition S a I c = ∑ σ : SupportedPermutation I,
      if c ∈ σ.1.cycleFactorsFinset then cycleMultiplier a σ.1 * permutationActivity S I σ.1 else 0 := by
  classical
  unfold markedActivePartition
  calc
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : SupportedPermutation I => c ∈ σ.1.cycleFactorsFinset),
        cycleMultiplier a σ.1 * permutationActivity S I σ.1 :=
      (Finset.sum_subtype _ (by simp) _).symm
    _ = _ := by rw [Finset.sum_filter]

theorem markedActivePartition_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (I : Finset ι) (c : Equiv.Perm ι) :
    0 ≤ markedActivePartition S a I c :=
  Finset.sum_nonneg (fun σ _ => mul_nonneg (cycleMultiplier_nonneg a ha σ.1.1)
    (permutationActivity_nonneg S hS I σ.1.1))

def markedCyclePartition (S : Profile ι) (τ z : ℂ) (a : Equiv.Perm ι → ℝ)
    (J : Finset ι) (c : Equiv.Perm ι) : ℝ :=
  ∑ I ∈ J.powerset, ‖matchingValue S τ (J \ I) z‖ ^ 2 * markedActivePartition S a I c

theorem markedCyclePartition_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) (c : Equiv.Perm ι) :
    0 ≤ markedCyclePartition S τ z a J c :=
  Finset.sum_nonneg (fun I _ => mul_nonneg (sq_nonneg _) (markedActivePartition_nonneg S hS a ha I c))

theorem markedActivePartition_zero_of_not_cycle (S : Profile ι) (a : Equiv.Perm ι → ℝ)
    (I : Finset ι) (c : Equiv.Perm ι) (hc : ¬c.IsCycle) : markedActivePartition S a I c = 0 := by
  classical
  rw [markedActivePartition_eq_indicator_sum]
  apply Finset.sum_eq_zero
  intro σ _
  exact ite_eq_right (fun h => hc (Equiv.Perm.mem_cycleFactorsFinset_iff.mp h).1)

theorem markedCyclePartition_zero_of_not_cycle (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (c : Equiv.Perm ι) (hc : ¬c.IsCycle) :
    markedCyclePartition S τ z a J c = 0 := by
  unfold markedCyclePartition
  simp only [markedActivePartition_zero_of_not_cycle S a _ c hc, mul_zero, Finset.sum_const_zero]

/-- The exact numerator of a specified-cycle inclusion probability. -/
theorem markedCyclePartition_factor (S : Profile ι) (τ z : ℂ) (a : Equiv.Perm ι → ℝ)
    (J : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hJ : c.support ⊆ J) :
    markedCyclePartition S τ z a J c = (a c * permutationActivity S c.support c) *
      weightedCyclePartition S τ z a (J \ c.support) := by
  classical
  let K := c.support
  let A := a c * permutationActivity S c.support c
  let f (L : Finset ι) := ‖matchingValue S τ ((J \ K) \ L) z‖ ^ 2 * weightedActivePartition S a L
  unfold markedCyclePartition
  calc
    _ = ∑ I ∈ J.powerset.filter (fun I => K ⊆ I), A * f (I \ K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I _
      by_cases hI : K ⊆ I
      · rw [ite_eq_left hI]
        dsimp [A, f, K]
        rw [markedActivePartition_factor S a I c hc hI,
          complement_sdiff_decomposition J I c.support hI]
        ring
      · rw [ite_eq_right hI, markedActivePartition_zero_of_not_subset S a I c hI, mul_zero]
    _ = A * ∑ I ∈ J.powerset.filter (fun I => K ⊆ I), f (I \ K) := (Finset.mul_sum _ _ _).symm
    _ = A * ∑ L ∈ (J \ K).powerset, f L := by rw [sum_supersets_sdiff K J hJ f]
    _ = _ := rfl

theorem markedCyclePartition_ratio (S : Profile ι) (τ z : ℂ) (a : Equiv.Perm ι → ℝ)
    (J : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hJ : c.support ⊆ J) :
    markedCyclePartition S τ z a J c / weightedCyclePartition S τ z a J =
      (a c * permutationActivity S c.support c) *
        (weightedCyclePartition S τ z a (J \ c.support) / weightedCyclePartition S τ z a J) := by
  rw [markedCyclePartition_factor S τ z a J c hc hJ, mul_div_assoc]

/-- The finite specified-cycle bound used in the interpolation proof. -/
theorem cycle_inclusion_ratio_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c)
    (J : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hJ : c.support ⊆ J) :
    markedCyclePartition S (ρ : ℂ) z a J c / weightedCyclePartition S (ρ : ℂ) z a J ≤
      (a c * permutationActivity S c.support c) / matchingDeletionScale ρ z ^ (2 * c.support.card) := by
  rw [markedCyclePartition_ratio S (ρ : ℂ) z a J c hc hJ]
  have h := mul_le_mul_of_nonneg_left
    (weightedCyclePartition_deletion_ratio S hS hsym hrow ρ hρ hz a ha c.support J hJ)
    (mul_nonneg (ha c) (permutationActivity_nonneg S hS c.support c))
  simpa only [mul_one_div] using h

end EllipticLaw
