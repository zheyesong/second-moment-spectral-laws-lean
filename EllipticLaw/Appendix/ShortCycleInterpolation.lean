module

public import EllipticLaw.Appendix.LongCycleInterpolation
public import EllipticLaw.Appendix.CycleTraceBounds

/-! # The short-cycle part of logarithmic interpolation -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def cycleLogContribution (S : Profile ι) (τ z : ℂ) (a : Equiv.Perm ι → ℝ)
    (J : Finset ι) (t : ℝ) (c : Equiv.Perm ι) : ℝ :=
  |Real.log (a c)| * (markedCyclePartition S τ z (interpolatedCycleMultiplier a t) J c /
    weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J)

theorem cycleLogContribution_zero_of_not_cycle (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ) (c : Equiv.Perm ι) (hc : ¬c.IsCycle) :
    cycleLogContribution S τ z a J t c = 0 := by
  simp [cycleLogContribution, markedCyclePartition_zero_of_not_cycle S τ z _ J c hc]

theorem sum_short_cycleLogContribution (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ) (k : ℕ) :
    (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm ι => c.support.card < k),
      cycleLogContribution S τ z a J t c) =
      ∑ c ∈ shortCycles k, cycleLogContribution S τ z a J t c := by
  classical
  symm
  apply Finset.sum_subset
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_shortCycles k c).mp hc).2⟩
  · intro c hc hn
    apply cycleLogContribution_zero_of_not_cycle S τ z a J t c
    intro hcyc
    exact hn ((mem_shortCycles k c).mpr ⟨hcyc, (Finset.mem_filter.mp hc).2⟩)

theorem PairLaw.cycleLogContribution_bound (P : PairLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (hrow : ∀ i, ∑ j, S i j ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {z : ℂ} (hz : z ∉ focalSegment ρ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (c : Equiv.Perm ι) (hc : c.IsCycle) :
    cycleLogContribution S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t c ≤
      (max P.gamma 2 * pairCycleLogBound P / matchingDeletionScale ρ z ^ (2 * c.support.card)) *
        permutationActivity S c.support c := by
  let a : Equiv.Perm ι → ℝ := interpolatedCycleMultiplier (pairCycleMultiplier P) t
  have ha (c : Equiv.Perm ι) : 0 ≤ a c :=
    (interpolatedCycleMultiplier_pos (pairCycleMultiplier P : Equiv.Perm ι → ℝ) t c).le
  have hZ := weightedCyclePartition_pos_off_segment S hS hsym hrow ρ hρ hz a ha Finset.univ
  have hr : 0 ≤ markedCyclePartition S (ρ : ℂ) z a Finset.univ c /
      weightedCyclePartition S (ρ : ℂ) z a Finset.univ :=
    div_nonneg (markedCyclePartition_nonneg S hS _ _ a ha _ _) hZ.le
  have hinc := cycle_inclusion_ratio_bound S hS hsym hrow ρ hρ hz a ha
    Finset.univ c hc (Finset.subset_univ _)
  have hact := permutationActivity_nonneg S hS c.support c
  have hδ := pow_nonneg (matchingDeletionScale_pos ρ hz).le (2 * c.support.card)
  calc
    _ ≤ pairCycleLogBound P * (markedCyclePartition S (ρ : ℂ) z a Finset.univ c /
        weightedCyclePartition S (ρ : ℂ) z a Finset.univ) :=
      mul_le_mul_of_nonneg_right (P.abs_log_pairCycleMultiplier_le c) hr
    _ ≤ pairCycleLogBound P * ((a c * permutationActivity S c.support c) /
        matchingDeletionScale ρ z ^ (2 * c.support.card)) :=
      mul_le_mul_of_nonneg_left hinc P.pairCycleLogBound_nonneg
    _ ≤ pairCycleLogBound P * ((max P.gamma 2 * permutationActivity S c.support c) /
        matchingDeletionScale ρ z ^ (2 * c.support.card)) := by
      apply mul_le_mul_of_nonneg_left _ P.pairCycleLogBound_nonneg
      apply div_le_div_of_nonneg_right _ hδ
      exact mul_le_mul_of_nonneg_right (P.interpolatedCycleMultiplier_le ht c) hact
    _ = _ := by ring

def shortCycleCoefficient (P : PairLaw) (δ : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, max P.gamma 2 * pairCycleLogBound P / δ ^ (2 * j)

theorem PairLaw.shortCycleCoefficient_nonneg (P : PairLaw) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ shortCycleCoefficient P δ k := by
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _))
    P.pairCycleLogBound_nonneg) (pow_nonneg hδ _)

theorem PairLaw.short_cycle_interpolation_bound (P : PairLaw) (S : Profile ι)
    (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm ι => c.support.card < k),
      cycleLogContribution S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t c) ≤
      shortCycleCoefficient P (matchingDeletionScale ρ z) k * ((Fintype.card ι : ℝ) * ε) := by
  rw [sum_short_cycleLogContribution]
  apply le_trans (Finset.sum_le_sum (fun c hc => P.cycleLogContribution_bound S hS.nonneg
    hS.symmetric (fun i => (hS.row_sum i).le) ρ hρ hz ht c ((mem_shortCycles k c).mp hc).1))
  unfold shortCycleCoefficient
  apply short_cycle_activity_bound S hS hε₀ hε
    (fun j => max P.gamma 2 * pairCycleLogBound P / matchingDeletionScale ρ z ^ (2 * j)) _ k
  intro j
  exact div_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _))
    P.pairCycleLogBound_nonneg) (pow_nonneg (matchingDeletionScale_pos ρ hz).le _)

end EllipticLaw
