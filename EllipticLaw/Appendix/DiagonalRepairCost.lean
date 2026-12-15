module

public import EllipticLaw.Appendix.DiagonalExpansion
public import EllipticLaw.Appendix.WeightedPartitionDeletion
public import EllipticLaw.Appendix.PairCycleMultipliers

/-!
# Appendix A.2: the logarithmic cost of diagonal repair

The exact fixed-point expansion and the deletion bound control all repaired
subsets using the original profile. No row bound on the repaired matrix is
needed.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem weightedCyclePartition_le_addDiagonal (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) :
    weightedCyclePartition S τ z a J ≤ weightedCyclePartition (addDiagonal S d) τ z a J := by
  classical
  rw [weightedCyclePartition_addDiagonal]
  have h := Finset.single_le_sum (s := J.powerset)
    (f := fun K => (∏ i ∈ K, d i) * weightedCyclePartition S τ z a (J \ K))
    (fun K _ => mul_nonneg (Finset.prod_nonneg (fun i _ => hd i))
      (weightedCyclePartition_nonneg S hS τ z a ha _)) (Finset.empty_mem_powerset J)
  simpa only [Finset.prod_empty, Finset.sdiff_empty, one_mul] using h

omit [Fintype ι] [LinearOrder ι] in
theorem diagonal_weight_product (d : ι → ℝ) (δ : ℝ) (K : Finset ι) :
    (∏ i ∈ K, d i / δ ^ 2) = (∏ i ∈ K, d i) / δ ^ (2 * K.card) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, ← pow_mul]

theorem weightedCyclePartition_addDiagonal_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) :
    weightedCyclePartition (addDiagonal S d) (ρ : ℂ) z a J ≤
      weightedCyclePartition S (ρ : ℂ) z a J * ∏ i ∈ J, (1 + d i / matchingDeletionScale ρ z ^ 2) := by
  classical
  rw [weightedCyclePartition_addDiagonal, Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K hK
  have hdel := weightedCyclePartition_delete_set S hS hsym hrow ρ hρ hz a ha K J
    (Finset.mem_powerset.mp hK)
  have hδ := pow_pos (matchingDeletionScale_pos ρ hz) (2 * K.card)
  have hratio : weightedCyclePartition S (ρ : ℂ) z a (J \ K) ≤
      weightedCyclePartition S (ρ : ℂ) z a J / matchingDeletionScale ρ z ^ (2 * K.card) :=
    (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hdel)
  apply (mul_le_mul_of_nonneg_left hratio (Finset.prod_nonneg (fun i _ => hd i))).trans_eq
  rw [diagonal_weight_product]
  ring

theorem weightedCyclePartition_diagonal_log_cost (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 ≤ a c) (J : Finset ι) :
    0 ≤ Real.log (weightedCyclePartition (addDiagonal S d) (ρ : ℂ) z a J) -
      Real.log (weightedCyclePartition S (ρ : ℂ) z a J) ∧
    Real.log (weightedCyclePartition (addDiagonal S d) (ρ : ℂ) z a J) -
      Real.log (weightedCyclePartition S (ρ : ℂ) z a J) ≤
        (∑ i ∈ J, d i) / matchingDeletionScale ρ z ^ 2 := by
  have hZ := weightedCyclePartition_pos_off_segment S hS hsym hrow ρ hρ hz a ha J
  have hmono := weightedCyclePartition_le_addDiagonal S hS d hd (ρ : ℂ) z a ha J
  have hZrepair := hZ.trans_le hmono
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hZ hmono)
  · have hb := weightedCyclePartition_addDiagonal_bound S hS hsym hrow ρ hρ hz d hd a ha J
    have hprod : (∏ i ∈ J, (1 + d i / matchingDeletionScale ρ z ^ 2)) ≤
        Real.exp ((∑ i ∈ J, d i) / matchingDeletionScale ρ z ^ 2) := by
      rw [Finset.sum_div, Real.exp_sum]
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg zero_le_one (div_nonneg (hd i) (sq_nonneg _))
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (d i / matchingDeletionScale ρ z ^ 2)
    have hlog := Real.log_le_log hZrepair (hb.trans (mul_le_mul_of_nonneg_left hprod hZ.le))
    rw [Real.log_mul hZ.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    linarith

theorem matchingPartition_diagonal_log_cost (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ Real.log (matchingPartition (addDiagonal S (fun _ => ε)) (ρ : ℂ) z) -
      Real.log (matchingPartition S (ρ : ℂ) z) ∧
    Real.log (matchingPartition (addDiagonal S (fun _ => ε)) (ρ : ℂ) z) -
      Real.log (matchingPartition S (ρ : ℂ) z) ≤
        (Fintype.card ι : ℝ) * ε / matchingDeletionScale ρ z ^ 2 := by
  have h := weightedCyclePartition_diagonal_log_cost S hS hsym hrow ρ hρ hz
    (fun _ => ε) (fun _ => hε) (fun _ => 1) (fun _ => zero_le_one) Finset.univ
  simpa only [weightedCyclePartition_unit_full, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end EllipticLaw
