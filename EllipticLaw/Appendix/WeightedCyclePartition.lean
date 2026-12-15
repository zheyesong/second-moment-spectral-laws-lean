module

public import EllipticLaw.Appendix.SupportedPermutations
public import EllipticLaw.Appendix.MatchingSetDeletion

/-!
# Appendix A.1: positive cycle-weighted matching partitions

The multiplier is arbitrary at each nontrivial directed cycle. This permits
interpolation between unit multipliers and the reciprocal-pair weights.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def cycleMultiplier (a : Equiv.Perm ι → ℝ) (σ : Equiv.Perm ι) : ℝ :=
  ∏ c ∈ σ.cycleFactorsFinset, a c

def weightedActivePartition (S : Profile ι) (a : Equiv.Perm ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ σ : SupportedPermutation I, cycleMultiplier a σ.1 * permutationActivity S I σ.1

def weightedCyclePartition (S : Profile ι) (τ z : ℂ) (a : Equiv.Perm ι → ℝ) (J : Finset ι) : ℝ :=
  ∑ I ∈ J.powerset, ‖matchingValue S τ (J \ I) z‖ ^ 2 * weightedActivePartition S a I

theorem cycleMultiplier_nonneg (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c)
    (σ : Equiv.Perm ι) : 0 ≤ cycleMultiplier a σ :=
  Finset.prod_nonneg (fun c _ => ha c)

theorem weightedActivePartition_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (I : Finset ι) :
    0 ≤ weightedActivePartition S a I :=
  Finset.sum_nonneg (fun σ _ => mul_nonneg (cycleMultiplier_nonneg a ha σ.1)
    (permutationActivity_nonneg S hS I σ.1))

theorem weightedCyclePartition_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) :
    0 ≤ weightedCyclePartition S τ z a J :=
  Finset.sum_nonneg (fun I _ => mul_nonneg (sq_nonneg _)
    (weightedActivePartition_nonneg S hS a ha I))

theorem weightedActivePartition_as_induced (S : Profile ι) (a : Equiv.Perm ι → ℝ) (I : Finset ι) :
    weightedActivePartition S a I = ∑ π : Equiv.Perm {i // i ∈ I},
      cycleMultiplier a (π.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) *
        ∏ i : {i // i ∈ I}, S (π i) i := by
  classical
  unfold weightedActivePartition
  calc
    _ = ∑ σ : SupportedPermutation I, cycleMultiplier a σ.1 *
        ∏ i : {i // i ∈ I}, S (supportedPermutationEquiv I σ i) i := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [permutationActivity_as_induced]
    _ = _ := by
      have h := (supportedPermutationEquiv I).sum_comp
        (fun π => cycleMultiplier a (π.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) *
          ∏ i : {i // i ∈ I}, S (π i) i)
      convert! h using 1
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      exact congrArg (cycleMultiplier a) (congrArg Subtype.val
        ((supportedPermutationEquiv I).symm_apply_apply σ)).symm

@[simp] theorem weightedActivePartition_empty (S : Profile ι) (a : Equiv.Perm ι → ℝ) :
    weightedActivePartition S a ∅ = 1 := by
  classical
  unfold weightedActivePartition
  rw [Fintype.sum_unique]
  have hid : (default : SupportedPermutation (∅ : Finset ι)).1 = 1 := by
    apply Equiv.ext
    intro i
    exact (default : SupportedPermutation (∅ : Finset ι)).property i (Finset.notMem_empty i)
  rw [hid]
  simp [cycleMultiplier, permutationActivity]

theorem matching_full_term_le_weightedPartition (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) :
    ‖matchingValue S τ J z‖ ^ 2 ≤ weightedCyclePartition S τ z a J := by
  classical
  have h := Finset.single_le_sum (s := J.powerset)
    (f := fun I => ‖matchingValue S τ (J \ I) z‖ ^ 2 * weightedActivePartition S a I)
    (fun I _ => mul_nonneg (sq_nonneg _) (weightedActivePartition_nonneg S hS a ha I))
    (Finset.empty_mem_powerset J)
  convert! h using 1
  simp only [Finset.sdiff_empty, weightedActivePartition_empty, mul_one]

theorem weightedCyclePartition_pos_off_segment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) :
    0 < weightedCyclePartition S (ρ : ℂ) z a J :=
  (sq_pos_of_pos (norm_pos_iff.mpr (matchingValue_ne_zero_off_focalSegment S hS hsym hrow ρ hρ hz J))).trans_le
    (matching_full_term_le_weightedPartition S hS (ρ : ℂ) z a ha J)

end EllipticLaw
