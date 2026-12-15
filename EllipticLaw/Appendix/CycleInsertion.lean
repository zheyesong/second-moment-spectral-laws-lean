module

public import EllipticLaw.Appendix.WeightedCyclePartition

/-!
# Appendix A.1: inserting one prescribed nontrivial cycle

A permutation containing a fixed cycle is uniquely the product of that cycle
and a permutation supported on the remaining vertices. Both its activity and
its cycle multiplier factor under this bijection.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem permutation_supported_on_own_support (σ : Equiv.Perm ι) : SupportedOn σ.support σ :=
  fun _ hi => Equiv.Perm.notMem_support.mp hi

theorem cycleMultiplier_mul_of_disjoint (a : Equiv.Perm ι → ℝ) {σ π : Equiv.Perm ι}
    (h : Equiv.Perm.Disjoint σ π) : cycleMultiplier a (σ * π) = cycleMultiplier a σ * cycleMultiplier a π := by
  unfold cycleMultiplier
  rw [h.cycleFactorsFinset_mul_eq_union, Finset.prod_union h.disjoint_cycleFactorsFinset]

omit [Fintype ι] in
theorem permutationActivity_disjoint_union (S : Profile ι) (I J : Finset ι)
    (σ π : Equiv.Perm ι) (hσ : SupportedOn I σ) (hπ : SupportedOn J π) (hIJ : Disjoint I J) :
    permutationActivity S (I ∪ J) (σ * π) = permutationActivity S I σ * permutationActivity S J π := by
  unfold permutationActivity
  rw [Finset.prod_union hIJ]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ J := fun hj => Finset.disjoint_left.mp hIJ hi hj
    rw [Equiv.Perm.mul_apply, hπ i hnot]
  · apply Finset.prod_congr rfl
    intro i hi
    have hpi : π i ∈ J := (hπ.mem_iff i).mpr hi
    have hnot : π i ∉ I := fun hj => Finset.disjoint_left.mp hIJ hj hpi
    rw [Equiv.Perm.mul_apply, hσ (π i) hnot]

abbrev PermutationWithCycle (I : Finset ι) (c : Equiv.Perm ι) :=
  {σ : SupportedPermutation I // c ∈ σ.1.cycleFactorsFinset}

noncomputable instance permutationWithCycleFintype (I : Finset ι) (c : Equiv.Perm ι) :
    Fintype (PermutationWithCycle I c) := Fintype.ofFinite _

theorem cycle_disjoint_remaining (I : Finset ι) (c : Equiv.Perm ι)
    (τ : SupportedPermutation (I \ c.support)) : Equiv.Perm.Disjoint c τ.1 := by
  apply (permutation_supported_on_own_support c).disjoint τ.property
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (Finset.mem_sdiff.mp hj).2 hi

def insertPrescribedCycle (I : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hI : c.support ⊆ I)
    (τ : SupportedPermutation (I \ c.support)) : PermutationWithCycle I c := by
  have hs : SupportedOn I (c * τ.1) := by
    intro i hi
    have ht : i ∉ I \ c.support := fun h => hi (Finset.mem_sdiff.mp h).1
    have hcnot : i ∉ c.support := fun h => hi (hI h)
    rw [Equiv.Perm.mul_apply, τ.property i ht]
    exact Equiv.Perm.notMem_support.mp hcnot
  have hf : c ∈ (c * τ.1).cycleFactorsFinset := by
    rw [(cycle_disjoint_remaining I c τ).cycleFactorsFinset_mul_eq_union,
      hc.cycleFactorsFinset_eq_singleton]
    simp
  exact ⟨⟨c * τ.1, hs⟩, hf⟩

def removePrescribedCycle (I : Finset ι) (c : Equiv.Perm ι) (hI : c.support ⊆ I)
    (σ : PermutationWithCycle I c) : SupportedPermutation (I \ c.support) := by
  refine ⟨c⁻¹ * σ.1.1, ?_⟩
  intro i hi
  change c.symm (σ.1.1 i) = i
  by_cases hmem : i ∈ I
  · have hci : i ∈ c.support := by
      by_contra hn
      exact hi (Finset.mem_sdiff.mpr ⟨hmem, hn⟩)
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp σ.property).2 i hci,
      Equiv.symm_apply_apply]
  · rw [σ.1.property i hmem]
    have hnot : i ∉ c.support := fun h => hmem (hI h)
    exact c.symm_apply_eq.mpr (Equiv.Perm.notMem_support.mp hnot).symm

def prescribedCycleEquiv (I : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hI : c.support ⊆ I) :
    SupportedPermutation (I \ c.support) ≃ PermutationWithCycle I c where
  toFun := insertPrescribedCycle I c hc hI
  invFun := removePrescribedCycle I c hI
  left_inv τ := by
    apply Subtype.ext
    change c⁻¹ * (c * τ.1) = τ.1
    simp
  right_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    change c * (c⁻¹ * σ.1.1) = σ.1.1
    simp

theorem prescribedCycle_activity (S : Profile ι) (I : Finset ι) (c : Equiv.Perm ι)
    (hI : c.support ⊆ I) (τ : SupportedPermutation (I \ c.support)) :
    permutationActivity S I (c * τ.1) =
      permutationActivity S c.support c * permutationActivity S (I \ c.support) τ.1 := by
  have hd : Disjoint c.support (I \ c.support) := by
    rw [Finset.disjoint_left]
    exact fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi
  have heq : c.support ∪ (I \ c.support) = I := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · exact fun h => h.elim (fun hc => hI hc) And.left
    · intro h
      by_cases hc : i ∈ c.support
      · exact Or.inl hc
      · exact Or.inr ⟨h, hc⟩
  exact (congrArg (fun J => permutationActivity S J (c * τ.1)) heq).symm.trans
    (permutationActivity_disjoint_union S c.support (I \ c.support) c τ.1
      (permutation_supported_on_own_support c) τ.property hd)

theorem prescribedCycle_weight (S : Profile ι) (a : Equiv.Perm ι → ℝ)
    (I : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hI : c.support ⊆ I)
    (τ : SupportedPermutation (I \ c.support)) :
    cycleMultiplier a (c * τ.1) * permutationActivity S I (c * τ.1) =
      (a c * permutationActivity S c.support c) *
        (cycleMultiplier a τ.1 * permutationActivity S (I \ c.support) τ.1) := by
  rw [cycleMultiplier_mul_of_disjoint a (cycle_disjoint_remaining I c τ),
    prescribedCycle_activity S I c hI τ]
  have hmult : cycleMultiplier a c = a c := by
    simp [cycleMultiplier, hc.cycleFactorsFinset_eq_singleton]
  rw [hmult]
  ring

def markedActivePartition (S : Profile ι) (a : Equiv.Perm ι → ℝ)
    (I : Finset ι) (c : Equiv.Perm ι) : ℝ :=
  ∑ σ : PermutationWithCycle I c, cycleMultiplier a σ.1.1 * permutationActivity S I σ.1.1

theorem markedActivePartition_factor (S : Profile ι) (a : Equiv.Perm ι → ℝ)
    (I : Finset ι) (c : Equiv.Perm ι) (hc : c.IsCycle) (hI : c.support ⊆ I) :
    markedActivePartition S a I c =
      (a c * permutationActivity S c.support c) * weightedActivePartition S a (I \ c.support) := by
  classical
  unfold markedActivePartition weightedActivePartition
  calc
    _ = ∑ τ : SupportedPermutation (I \ c.support),
        cycleMultiplier a (c * τ.1) * permutationActivity S I (c * τ.1) :=
      ((prescribedCycleEquiv I c hc hI).sum_comp
        (fun σ => cycleMultiplier a σ.1.1 * permutationActivity S I σ.1.1)).symm
    _ = ∑ τ : SupportedPermutation (I \ c.support),
        (a c * permutationActivity S c.support c) *
          (cycleMultiplier a τ.1 * permutationActivity S (I \ c.support) τ.1) := by
      apply Finset.sum_congr rfl
      intro τ _
      exact prescribedCycle_weight S a I c hc hI τ
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem markedActivePartition_zero_of_not_subset (S : Profile ι) (a : Equiv.Perm ι → ℝ)
    (I : Finset ι) (c : Equiv.Perm ι) (hI : ¬c.support ⊆ I) : markedActivePartition S a I c = 0 := by
  let : IsEmpty (PermutationWithCycle I c) := ⟨fun σ => hI
    ((Equiv.Perm.mem_cycleFactorsFinset_support_le σ.property).trans
      ((supportedOn_iff_support_subset I σ.1.1).mp σ.1.property))⟩
  simp [markedActivePartition]

end EllipticLaw
