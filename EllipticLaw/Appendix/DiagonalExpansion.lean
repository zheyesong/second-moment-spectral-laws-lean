module

public import EllipticLaw.Appendix.FixedVertices
public import EllipticLaw.Appendix.SubsetRemoval

/-! # Appendix A.2: exact expansion after adding diagonal weights -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def addDiagonal (S : Profile ι) (d : ι → ℝ) : Profile ι :=
  fun i j => S i j + if i = j then d j else 0

omit [Fintype ι] in
theorem addDiagonal_offDiag (S : Profile ι) (d : ι → ℝ) (i j : ι) (h : i ≠ j) :
    addDiagonal S d i j = S i j := by simp [addDiagonal, h]

omit [Fintype ι] in
theorem matchingPolynomial_addDiagonal (S : Profile ι) (d : ι → ℝ) (τ : ℂ) (J : Finset ι) :
    matchingPolynomial (addDiagonal S d) τ J = matchingPolynomial S τ J :=
  matchingPolynomial_congr_offDiag (addDiagonal_offDiag S d) τ J

omit [Fintype ι] in
theorem addDiagonal_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (i j : ι) : 0 ≤ addDiagonal S d i j := by
  unfold addDiagonal
  apply add_nonneg (hS i j)
  split_ifs
  · exact hd j
  · exact le_rfl

theorem prod_fixed_indicators (d : ι → ℝ) (K : Finset ι) (σ : Equiv.Perm ι) :
    (∏ i ∈ K, if σ i = i then d i else 0) =
      if ∀ i ∈ K, σ i = i then ∏ i ∈ K, d i else 0 := by
  classical
  by_cases h : ∀ i ∈ K, σ i = i
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl (fun i hi => ite_eq_left (h i hi))
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hn)

theorem permutationActivity_addDiagonal (S : Profile ι) (d : ι → ℝ)
    (I : Finset ι) (σ : Equiv.Perm ι) :
    permutationActivity (addDiagonal S d) I σ =
      ∑ K ∈ I.powerset, if ∀ i ∈ K, σ i = i then
        (∏ i ∈ K, d i) * permutationActivity S (I \ K) σ else 0 := by
  classical
  unfold permutationActivity addDiagonal
  simp_rw [add_comm (S (σ _) _)]
  rw [Finset.prod_add]
  simp_rw [prod_fixed_indicators]
  apply Finset.sum_congr rfl
  intro K _
  split_ifs <;> simp

theorem weightedActivePartition_addDiagonal (S : Profile ι) (d : ι → ℝ)
    (a : Equiv.Perm ι → ℝ) (I : Finset ι) :
    weightedActivePartition (addDiagonal S d) a I =
      ∑ K ∈ I.powerset, (∏ i ∈ K, d i) * weightedActivePartition S a (I \ K) := by
  classical
  unfold weightedActivePartition
  simp_rw [permutationActivity_addDiagonal, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  have he (σ : SupportedPermutation I) :
      cycleMultiplier a σ.1 * (if ∀ i ∈ K, σ.1 i = i then
        (∏ i ∈ K, d i) * permutationActivity S (I \ K) σ.1 else 0) =
      (∏ i ∈ K, d i) * (if ∀ i ∈ K, σ.1 i = i then
        cycleMultiplier a σ.1 * permutationActivity S (I \ K) σ.1 else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact sum_supported_fixing I K (fun σ => cycleMultiplier a σ * permutationActivity S (I \ K) σ)

/-- Adding diagonal entries marks an arbitrary subset of fixed points. -/
theorem weightedCyclePartition_addDiagonal (S : Profile ι) (d : ι → ℝ)
    (τ z : ℂ) (a : Equiv.Perm ι → ℝ) (J : Finset ι) :
    weightedCyclePartition (addDiagonal S d) τ z a J =
      ∑ K ∈ J.powerset, (∏ i ∈ K, d i) * weightedCyclePartition S τ z a (J \ K) := by
  classical
  unfold weightedCyclePartition
  simp only [matchingValue, matchingPolynomial_addDiagonal, weightedActivePartition_addDiagonal]
  simp_rw [Finset.mul_sum]
  rw [sum_subsets_swap]
  apply Finset.sum_congr rfl
  intro K hK
  let f (L : Finset ι) := ‖matchingValue S τ ((J \ K) \ L) z‖ ^ 2 * weightedActivePartition S a L
  calc
    _ = (∏ i ∈ K, d i) * ∑ I ∈ J.powerset.filter (fun I => K ⊆ I), f (I \ K) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      dsimp [f]
      rw [complement_sdiff_decomposition J I K (Finset.mem_filter.mp hI).2]
      ring
    _ = (∏ i ∈ K, d i) * ∑ L ∈ (J \ K).powerset, f L := by
      rw [sum_supersets_sdiff K J (Finset.mem_powerset.mp hK) f]
    _ = _ := by rw [Finset.mul_sum]

end EllipticLaw
