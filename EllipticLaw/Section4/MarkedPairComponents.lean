module

public import EllipticLaw.Section4.ComponentWeights
public import EllipticLaw.Section4.PairPermutationEvents

/-! # Simultaneously marked components of two weighted permutations -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem marked_pair_components_probability_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hrow : ∀ i, ∑ j, T i j ≤ 1)
    (M : Finset (PairComponent ι)) :
    (permutationPairLaw T hT hZ).eventMass (featureSubsetEvent pairComponents M) ≤
      (1 / Matrix.permanent T ^ 2) * ∏ c ∈ M, componentWeight T c := by
  classical
  let E := featureSubsetEvent pairComponents M
  let I := M.biUnion componentRows
  by_cases he : E.Nonempty
  · obtain ⟨p₀, hp₀⟩ := he
    have hM₀ : M ⊆ pairComponents p₀ := (Finset.mem_filter.mp hp₀).2
    have hsub : E ⊆ pairSpecifiedRows I I p₀.1 p₀.2 := by
      intro p hp
      have hM : M ⊆ pairComponents p := (Finset.mem_filter.mp hp).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i hi
        obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.mp hi
        exact (component_assignment_determined p p₀ c
          ((mem_pairComponents p c).mp (hM hc))
          ((mem_pairComponents p₀ c).mp (hM₀ hc)) i hic).1
      · intro i hi
        obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.mp hi
        exact (component_assignment_determined p p₀ c
          ((mem_pairComponents p c).mp (hM hc))
          ((mem_pairComponents p₀ c).mp (hM₀ hc)) i hic).2
    have hDisj : Set.PairwiseDisjoint (M : Set (PairComponent ι)) componentRows :=
      (pairComponents_pairwise_disjoint p₀).mono hM₀
    have hw : (∏ i ∈ I, T i (p₀.1 i)) * (∏ i ∈ I, T i (p₀.2 i)) =
        ∏ c ∈ M, componentWeight T c := by
      rw [← Finset.prod_mul_distrib]
      change (∏ i ∈ M.biUnion componentRows, T i (p₀.1 i) * T i (p₀.2 i)) = _
      rw [Finset.prod_biUnion hDisj]
      apply Finset.prod_congr rfl
      intro c hc
      exact (occurring_component_weight T p₀ c ((mem_pairComponents p₀ c).mp (hM₀ hc))).symm
    calc
      _ ≤ (permutationPairLaw T hT hZ).eventMass (pairSpecifiedRows I I p₀.1 p₀.2) :=
        FiniteLaw.eventMass_mono _ hsub
      _ ≤ ((∏ i ∈ I, T i (p₀.1 i)) * ∏ i ∈ I, T i (p₀.2 i)) / Matrix.permanent T ^ 2 :=
        pair_specified_rows_probability_bound T hT hZ hrow I I p₀.1 p₀.2
      _ = _ := by rw [hw]; ring
  · have hE : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    change (permutationPairLaw T hT hZ).eventMass E ≤ _
    rw [hE, FiniteLaw.eventMass, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun c _ => componentWeight_nonneg T hT c))

theorem marked_pair_components_exponential_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hrow : ∀ i, ∑ j, T i j ≤ 1)
    (v : PairComponent ι → ℝ) (hv : ∀ c, 0 ≤ v c) :
    (∑ p, (permutationPairLaw T hT hZ).mass p * ∏ c ∈ pairComponents p, (1 + v c)) ≤
      (1 / Matrix.permanent T ^ 2) * Real.exp (∑ c, v c * componentWeight T c) :=
  finite_feature_marking_exponential_bound _ pairComponents v (componentWeight T) hv
    (componentWeight_nonneg T hT) (by positivity)
    (marked_pair_components_probability_bound T hT hZ hrow)

end EllipticLaw.Section4
