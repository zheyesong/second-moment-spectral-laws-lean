module

public import EllipticLaw.Appendix.MarkedCycleSharpBound
public import EllipticLaw.Appendix.ShortCycleInterpolation

/-! # Short-cycle interpolation with exact distance to the focal segment -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.cycleLogContribution_distance_bound (P : PairLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (hrow : ∀ i, ∑ j, S i j ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {z : ℂ} (hz : z ∉ focalSegment ρ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (c : Equiv.Perm ι) (hc : c.IsCycle) :
    cycleLogContribution S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t c ≤
      (max P.gamma 2 * pairCycleLogBound P / Metric.infDist z (focalSegment ρ) ^ (2 * c.support.card)) *
        permutationActivity S c.support c := by
  let a : Equiv.Perm ι → ℝ := interpolatedCycleMultiplier (pairCycleMultiplier P) t
  have ha (c : Equiv.Perm ι) : 0 ≤ a c :=
    (interpolatedCycleMultiplier_pos (pairCycleMultiplier P : Equiv.Perm ι → ℝ) t c).le
  have hZ := weightedCyclePartition_pos_off_segment S hS hsym hrow ρ hρ hz a ha Finset.univ
  have hr : 0 ≤ markedCyclePartition S (ρ : ℂ) z a Finset.univ c /
      weightedCyclePartition S (ρ : ℂ) z a Finset.univ :=
    div_nonneg (markedCyclePartition_nonneg S hS _ _ a ha _ _) hZ.le
  have hinc := cycle_inclusion_distance_ratio_bound S hS hsym hrow ρ hρ hz a ha
    Finset.univ c hc (Finset.subset_univ _)
  have hact := permutationActivity_nonneg S hS c.support c
  have hδ := pow_nonneg (focalSegment_infDist_pos hz).le (2 * c.support.card)
  calc
    _ ≤ pairCycleLogBound P * (markedCyclePartition S (ρ : ℂ) z a Finset.univ c /
        weightedCyclePartition S (ρ : ℂ) z a Finset.univ) :=
      mul_le_mul_of_nonneg_right (P.abs_log_pairCycleMultiplier_le c) hr
    _ ≤ pairCycleLogBound P * ((a c * permutationActivity S c.support c) /
        Metric.infDist z (focalSegment ρ) ^ (2 * c.support.card)) :=
      mul_le_mul_of_nonneg_left hinc P.pairCycleLogBound_nonneg
    _ ≤ pairCycleLogBound P * ((max P.gamma 2 * permutationActivity S c.support c) /
        Metric.infDist z (focalSegment ρ) ^ (2 * c.support.card)) := by
      apply mul_le_mul_of_nonneg_left _ P.pairCycleLogBound_nonneg
      apply div_le_div_of_nonneg_right _ hδ
      exact mul_le_mul_of_nonneg_right (P.interpolatedCycleMultiplier_le ht c) hact
    _ = _ := by ring

theorem PairLaw.short_cycle_distance_interpolation_bound (P : PairLaw) (S : Profile ι)
    (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm ι => c.support.card < k),
      cycleLogContribution S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t c) ≤
      shortCycleCoefficient P (Metric.infDist z (focalSegment ρ)) k * ((Fintype.card ι : ℝ) * ε) := by
  rw [sum_short_cycleLogContribution]
  apply le_trans (Finset.sum_le_sum (fun c hc => P.cycleLogContribution_distance_bound S hS.nonneg
    hS.symmetric (fun i => (hS.row_sum i).le) ρ hρ hz ht c ((mem_shortCycles k c).mp hc).1))
  unfold shortCycleCoefficient
  apply short_cycle_activity_bound S hS hε₀ hε
    (fun j => max P.gamma 2 * pairCycleLogBound P / Metric.infDist z (focalSegment ρ) ^ (2 * j)) _ k
  intro j
  exact div_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _))
    P.pairCycleLogBound_nonneg) (pow_nonneg (focalSegment_infDist_pos hz).le _)

end EllipticLaw
