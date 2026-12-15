module

public import EllipticLaw.Appendix.ShortCycleDistanceInterpolation

/-! # Appendix A.1: finite logarithmic comparison with the reference partition -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.cycleInterpolationSlope_distance_bound (P : PairLaw) (S : Profile ι)
    (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    |cycleInterpolationSlope S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t| ≤
      shortCycleCoefficient P (Metric.infDist z (focalSegment ρ)) k * ((Fintype.card ι : ℝ) * ε) +
        pairCycleLogBound P * ((Fintype.card ι : ℝ) / k) := by
  classical
  have hZ := weightedCyclePartition_pos_off_segment S hS.nonneg hS.symmetric
    (fun i => (hS.row_sum i).le) ρ hρ hz
    (interpolatedCycleMultiplier (pairCycleMultiplier P) t)
    (fun c => (interpolatedCycleMultiplier_pos _ t c).le) Finset.univ
  have habs := abs_cycleInterpolationSlope_le_marked S hS.nonneg (ρ : ℂ) z
    (pairCycleMultiplier P) Finset.univ t hZ
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : Equiv.Perm ι => c.support.card < k)
    (cycleLogContribution S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t)
  simp only [not_lt] at hsplit
  calc
    _ ≤ ∑ c, cycleLogContribution S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ t c := habs
    _ = _ := hsplit.symm
    _ ≤ _ := add_le_add (P.short_cycle_distance_interpolation_bound S hS hε₀ hε ρ hρ hz ht k)
      (P.long_cycle_interpolation_bound S hS.nonneg (ρ : ℂ) z Finset.univ t hZ hk)

theorem PairLaw.log_weightedPartition_distance_comparison (P : PairLaw) (S : Profile ι)
    (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ) {k : ℕ} (hk : 0 < k) :
    |Real.log (weightedCyclePartition S (ρ : ℂ) z (pairCycleMultiplier P) Finset.univ) -
      Real.log (matchingPartition S (ρ : ℂ) z)| ≤
      shortCycleCoefficient P (Metric.infDist z (focalSegment ρ)) k * ((Fintype.card ι : ℝ) * ε) +
        pairCycleLogBound P * ((Fintype.card ι : ℝ) / k) := by
  rw [← weightedCyclePartition_unit_full]
  apply log_weightedPartition_interpolation_bound S hS.nonneg hS.symmetric
    (fun i => (hS.row_sum i).le) ρ hρ hz (pairCycleMultiplier P) P.pairCycleMultiplier_pos
  intro t ht
  exact P.cycleInterpolationSlope_distance_bound S hS hε₀ hε ρ hρ hz ⟨ht.1, ht.2.le⟩ hk

theorem log_secondMoment_distance_comparison_bound {n : ℕ} (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ i j, S i j ≤ ε) (hτ : P.tau = (P.rho : ℂ))
    {z : ℂ} (hz : z ∉ focalSegment P.rho) {k : ℕ} (hk : 0 < k) :
    |Real.log (secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z) -
      Real.log (matchingPartition S (P.rho : ℂ) z)| ≤
      shortCycleCoefficient P (Metric.infDist z (focalSegment P.rho)) k * ((n : ℝ) * ε) +
        pairCycleLogBound P * ((n : ℝ) / k) := by
  rw [secondMoment_eq_pair_weightedPartition P D S hS.nonneg hS.symmetric, hτ]
  simpa only [Fintype.card_fin] using
    P.log_weightedPartition_distance_comparison S hS hε₀ hε P.rho (norm_nonneg _) hz hk

end EllipticLaw
