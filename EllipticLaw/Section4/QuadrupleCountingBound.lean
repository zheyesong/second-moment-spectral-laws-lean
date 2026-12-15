module

public import EllipticLaw.Section4.QuadrupleCycleEncoding
public import EllipticLaw.Section4.WeightedPairCycleBound

/-! # The factor three per cycle from a direct injection of quadruples -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem even_quadruple_pair_sum_bound (W : (Equiv.Perm ι × Equiv.Perm ι) → ℝ)
    (hW : ∀ p, 0 ≤ W p) :
    (∑ p : EvenPermutationQuadruples ι, W (quadruplePair p)) ≤
      ∑ p : Equiv.Perm ι × Equiv.Perm ι, (3 : ℝ) ^ (p.2⁻¹ * p.1).cycleFactorsFinset.card * W p := by
  classical
  calc
    _ ≤ ∑ x : PairCycleCode ι, W x.1 := by
      apply Finset.sum_le_sum_of_injOn quadrupleCycleCode
      · exact quadrupleCycleCode_injective.injOn
      · exact Finset.subset_univ _
      · intro p _
        exact le_rfl
      · intro x _ _
        exact hW x.1
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

def sharedPairWeight (k : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι) : ℝ :=
  ∏ i, if p.1 i = p.2 i then k i (p.1 i) else 1

def pairFourthWeight (T k : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι) : ℝ :=
  permutationWeight T p.1 * permutationWeight T p.2 * sharedPairWeight k p

theorem pairFourthWeight_nonneg (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hk : ∀ i j, 0 ≤ k i j) (p : Equiv.Perm ι × Equiv.Perm ι) : 0 ≤ pairFourthWeight T k p := by
  apply mul_nonneg (mul_nonneg (permutationWeight_nonneg T hT p.1) (permutationWeight_nonneg T hT p.2))
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hk i (p.1 i)
  · exact zero_le_one

theorem pairFourthWeight_row_formula (T k : Profile ι) (p : Equiv.Perm ι × Equiv.Perm ι) :
    pairFourthWeight T k p = ∏ i,
      if p.1 i = p.2 i then k i (p.1 i) * T i (p.1 i) ^ 2 else T i (p.1 i) * T i (p.2 i) := by
  unfold pairFourthWeight permutationWeight sharedPairWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with hi
  · rw [hi]
    ring
  · ring

theorem even_quadruple_weight_sum_bound (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hk : ∀ i j, 0 ≤ k i j) :
    (∑ p : EvenPermutationQuadruples ι, pairFourthWeight T k (quadruplePair p)) ≤
      Matrix.permanent T ^ 2 * pairCycleExpectation T hT hZ k := by
  apply (even_quadruple_pair_sum_bound (pairFourthWeight T k) (pairFourthWeight_nonneg T k hT hk)).trans_eq
  unfold pairCycleExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [fullPairMultiplier_eq_cycle_shared_product]
  simp only [permutationPairLaw, FiniteLaw.prod, permutationGibbsLaw_mass,
    pairFourthWeight, sharedPairWeight]
  field_simp [hZ.ne'] <;> ring

end EllipticLaw.Section4
