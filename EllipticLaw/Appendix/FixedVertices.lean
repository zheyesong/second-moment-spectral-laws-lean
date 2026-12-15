module

public import EllipticLaw.Appendix.WeightedCyclePartition

/-! # Removing vertices fixed by a supported permutation -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

abbrev PermutationFixing (I K : Finset ι) :=
  {σ : SupportedPermutation I // ∀ i ∈ K, σ.1 i = i}

instance permutationFixingFintype (I K : Finset ι) : Fintype (PermutationFixing I K) := Fintype.ofFinite _

def fixingVerticesEquiv (I K : Finset ι) : SupportedPermutation (I \ K) ≃ PermutationFixing I K where
  toFun σ := ⟨⟨σ.1, fun i hi => σ.property i (fun h => hi (Finset.mem_sdiff.mp h).1)⟩,
    fun i hi => σ.property i (fun h => (Finset.mem_sdiff.mp h).2 hi)⟩
  invFun σ := ⟨σ.1.1, by
    intro i hi
    by_cases hI : i ∈ I
    · have hK : i ∈ K := by
        by_contra hn
        exact hi (Finset.mem_sdiff.mpr ⟨hI, hn⟩)
      exact σ.property i hK
    · exact σ.1.property i hI⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

theorem sum_supported_fixing (I K : Finset ι) (f : Equiv.Perm ι → ℝ) :
    (∑ σ : SupportedPermutation I, if ∀ i ∈ K, σ.1 i = i then f σ.1 else 0) =
      ∑ σ : SupportedPermutation (I \ K), f σ.1 := by
  classical
  calc
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : SupportedPermutation I => ∀ i ∈ K, σ.1 i = i), f σ.1 := by
      rw [Finset.sum_filter]
    _ = ∑ σ : PermutationFixing I K, f σ.1.1 := by
      convert! Finset.sum_subtype
        (p := fun σ : SupportedPermutation I => ∀ i ∈ K, σ.1 i = i)
        (Finset.univ.filter (fun σ : SupportedPermutation I => ∀ i ∈ K, σ.1 i = i))
        (by simp) (fun σ : SupportedPermutation I => f σ.1) using 1
    _ = _ := ((fixingVerticesEquiv I K).sum_comp (fun σ => f σ.1.1)).symm

end EllipticLaw
