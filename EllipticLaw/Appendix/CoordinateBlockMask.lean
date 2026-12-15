module

public import EllipticLaw.Appendix.SplitConcatenatedCoordinates

/-! # Masks of independent coordinate groups and their relation to the concatenated split -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maskCoordinateBlocks (d : ι → ℕ) (J : Finset ι) (x : (i : ι) → Coordinates (d i)) :
    (i : ι) → Coordinates (d i) := fun i => if i ∈ J then x i else 0

def maskOutsideCoordinateBlocks (d : ι → ℕ) (J : Finset ι) (x : (i : ι) → Coordinates (d i)) :
    (i : ι) → Coordinates (d i) := fun i => if i ∈ J then 0 else x i

theorem unflattenCoordinateBlocks_zero (d : ι → ℕ) : unflattenCoordinateBlocks d 0 = 0 := by
  funext i
  ext j
  rfl

theorem splitConcatenatedEquiv_symm_zero (d : ι → ℕ) (J : Finset ι) :
    (splitConcatenatedEquiv d J).symm (0,0) = 0 := by
  classical
  funext b
  by_cases hb : b ∈ J
  · rw [splitConcatenatedEquiv_symm_of_mem _ _ _ _ hb,unflattenCoordinateBlocks_zero]
    rfl
  · rw [splitConcatenatedEquiv_symm_of_notMem _ _ _ _ hb,unflattenCoordinateBlocks_zero]
    rfl

theorem mask_splitConcatenated_left (d : ι → ℕ) (J : Finset ι)
    (y : Coordinates (blockCoordinateCount (fun i : {i // i ∈ J} => d i.1)))
    (z : Coordinates (blockCoordinateCount (fun i : {i // i ∉ J} => d i.1))) :
    maskCoordinateBlocks d J ((splitConcatenatedEquiv d J).symm (y,z)) =
      (splitConcatenatedEquiv d J).symm (y,0) := by
  classical
  funext b
  by_cases hb : b ∈ J
  · simp [maskCoordinateBlocks,hb,splitConcatenatedEquiv_symm_of_mem _ _ _ _ hb]
  · simp [maskCoordinateBlocks,hb,splitConcatenatedEquiv_symm_of_notMem _ _ _ _ hb,
      unflattenCoordinateBlocks_zero]

theorem mask_splitConcatenated_right (d : ι → ℕ) (J : Finset ι)
    (y : Coordinates (blockCoordinateCount (fun i : {i // i ∈ J} => d i.1)))
    (z : Coordinates (blockCoordinateCount (fun i : {i // i ∉ J} => d i.1))) :
    maskOutsideCoordinateBlocks d J ((splitConcatenatedEquiv d J).symm (y,z)) =
      (splitConcatenatedEquiv d J).symm (0,z) := by
  classical
  funext b
  by_cases hb : b ∈ J
  · simp [maskOutsideCoordinateBlocks,hb,splitConcatenatedEquiv_symm_of_mem _ _ _ _ hb,
      unflattenCoordinateBlocks_zero]
  · simp [maskOutsideCoordinateBlocks,hb,splitConcatenatedEquiv_symm_of_notMem _ _ _ _ hb]

theorem single_block_sum_mask_alternation (d : ι → ℕ) (J : Finset ι)
    (f : (i : ι) → Coordinates (d i) → ℝ) (x : (i : ι) → Coordinates (d i)) :
    (∑ i, f i (x i))-(∑ i, f i (maskCoordinateBlocks d J x i))-
      (∑ i, f i (maskOutsideCoordinateBlocks d J x i))+(∑ i, f i 0) = 0 := by
  have hp : ∀ i, f i (x i)-f i (maskCoordinateBlocks d J x i)-
      f i (maskOutsideCoordinateBlocks d J x i)+f i 0 = 0 := by
    intro i
    by_cases hi : i ∈ J <;> simp [maskCoordinateBlocks,maskOutsideCoordinateBlocks,hi]
  have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hp i)
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const_zero] using hh

end EllipticLaw
