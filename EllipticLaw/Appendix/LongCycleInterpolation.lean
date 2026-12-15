module

public import EllipticLaw.Appendix.PairCycleMultipliers
public import EllipticLaw.Appendix.CycleCounts

/-! # The long-cycle part of logarithmic interpolation -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem cycle_marked_average_filtered (S : Profile ι) (τ z : ℂ)
    (a ℓ : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ)
    (Q : Equiv.Perm ι → Prop) [DecidablePred Q] :
    (∑ c ∈ Finset.univ.filter Q, ℓ c *
      (markedCyclePartition S τ z (interpolatedCycleMultiplier a t) J c /
        weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J)) =
      ∑ ω : CycleConfiguration J,
        partitionProbability (cycleConfigurationBase S τ z J)
          (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t ω *
          ∑ c ∈ (cycleConfigurationFeatures J ω).filter Q, ℓ c := by
  simp_rw [← interpolatedFeatureProbability_eq_markedRatio S τ z a J t]
  exact finite_feature_average_filtered _ _ ℓ Q

theorem long_cycle_marked_sum_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) (a ℓ : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ)
    (hZ : 0 < weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J)
    {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L)
    (hℓ : ∀ c : Equiv.Perm ι, k ≤ c.support.card → |ℓ c| ≤ L) :
    (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm ι => k ≤ c.support.card), |ℓ c| *
      (markedCyclePartition S τ z (interpolatedCycleMultiplier a t) J c /
        weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J)) ≤
      L * ((Fintype.card ι : ℝ) / k) := by
  rw [cycle_marked_average_filtered]
  have hzexp : 0 < expPartition (cycleConfigurationBase S τ z J)
      (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t := by
    rwa [← interpolatedPartition_eq_expPartition S τ z a J t]
  apply probability_average_le
    (partitionProbability (cycleConfigurationBase S τ z J)
      (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t)
    _ (partitionProbability_nonneg _ _ (cycleConfigurationBase_nonneg S hS τ z J) t hzexp)
    (sum_partitionProbability _ _ t hzexp.ne')
  intro ω
  exact long_cycle_absolute_sum_le ω.2.1 hk ℓ hL (fun c _ hc => hℓ c hc)

theorem PairLaw.long_cycle_interpolation_bound (P : PairLaw) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (τ z : ℂ) (J : Finset ι) (t : ℝ)
    (hZ : 0 < weightedCyclePartition S τ z (interpolatedCycleMultiplier (pairCycleMultiplier P) t) J)
    {k : ℕ} (hk : 0 < k) :
    (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm ι => k ≤ c.support.card),
      |Real.log (pairCycleMultiplier P c)| *
      (markedCyclePartition S τ z (interpolatedCycleMultiplier (pairCycleMultiplier P) t) J c /
        weightedCyclePartition S τ z (interpolatedCycleMultiplier (pairCycleMultiplier P) t) J)) ≤
      pairCycleLogBound P * ((Fintype.card ι : ℝ) / k) :=
  long_cycle_marked_sum_le S hS τ z _ _ J t hZ hk P.pairCycleLogBound_nonneg
    (fun c _ => P.abs_log_pairCycleMultiplier_le c)

end EllipticLaw
