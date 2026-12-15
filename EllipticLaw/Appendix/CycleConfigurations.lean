module

public import EllipticLaw.Appendix.MarkedCyclePartition
public import EllipticLaw.Appendix.FiniteLogPartition

/-!
# Appendix A.1: one finite configuration space for cycle interpolation
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

abbrev CycleConfiguration (J : Finset ι) :=
  (I : {I : Finset ι // I ∈ J.powerset}) × SupportedPermutation I.1

def cycleConfigurationBase (S : Profile ι) (τ z : ℂ) (J : Finset ι) (ω : CycleConfiguration J) : ℝ :=
  ‖matchingValue S τ (J \ ω.1.1) z‖ ^ 2 * permutationActivity S ω.1.1 ω.2.1

def cycleConfigurationFeatures (J : Finset ι) (ω : CycleConfiguration J) : Finset (Equiv.Perm ι) :=
  ω.2.1.cycleFactorsFinset

omit [Fintype ι] in
theorem cycleConfigurationBase_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) (J : Finset ι) (ω : CycleConfiguration J) : 0 ≤ cycleConfigurationBase S τ z J ω :=
  mul_nonneg (sq_nonneg _) (permutationActivity_nonneg S hS _ _)

omit [LinearOrder ι] in
theorem sum_cycleConfiguration (J : Finset ι)
    (f : (I : Finset ι) → SupportedPermutation I → ℝ) :
    (∑ ω : CycleConfiguration J, f ω.1.1 ω.2) = ∑ I ∈ J.powerset, ∑ σ : SupportedPermutation I, f I σ := by
  classical
  calc
    _ = ∑ I : {I : Finset ι // I ∈ J.powerset}, ∑ σ : SupportedPermutation I.1, f I.1 σ :=
      Fintype.sum_sigma _
    _ = _ := (Finset.sum_subtype J.powerset (fun _ => Iff.rfl)
      (fun I => ∑ σ : SupportedPermutation I, f I σ)).symm

theorem weightedCyclePartition_eq_config_sum (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) :
    weightedCyclePartition S τ z a J = ∑ ω : CycleConfiguration J,
      cycleConfigurationBase S τ z J ω * cycleMultiplier a ω.2.1 := by
  classical
  symm
  calc
    _ = ∑ I ∈ J.powerset, ∑ σ : SupportedPermutation I,
        (‖matchingValue S τ (J \ I) z‖ ^ 2 * permutationActivity S I σ.1) * cycleMultiplier a σ.1 :=
      sum_cycleConfiguration J _
    _ = _ := by
      unfold weightedCyclePartition weightedActivePartition
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring

theorem markedCyclePartition_eq_config_sum (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (c : Equiv.Perm ι) :
    markedCyclePartition S τ z a J c = ∑ ω : CycleConfiguration J,
      if c ∈ cycleConfigurationFeatures J ω then
        cycleConfigurationBase S τ z J ω * cycleMultiplier a ω.2.1 else 0 := by
  classical
  symm
  calc
    _ = ∑ I ∈ J.powerset, ∑ σ : SupportedPermutation I,
        if c ∈ σ.1.cycleFactorsFinset then
          (‖matchingValue S τ (J \ I) z‖ ^ 2 * permutationActivity S I σ.1) * cycleMultiplier a σ.1
        else 0 := sum_cycleConfiguration J _
    _ = _ := by
      unfold markedCyclePartition
      simp_rw [markedActivePartition_eq_indicator_sum]
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hc : c ∈ σ.1.cycleFactorsFinset
      · simp only [hc, ite_true]
        ring
      · simp [hc]

def interpolatedCycleMultiplier (a : Equiv.Perm ι → ℝ) (t : ℝ) (c : Equiv.Perm ι) : ℝ :=
  Real.exp (t * Real.log (a c))

omit [LinearOrder ι] [Fintype ι] in
theorem interpolatedCycleMultiplier_pos (a : Equiv.Perm ι → ℝ) (t : ℝ) (c : Equiv.Perm ι) :
    0 < interpolatedCycleMultiplier a t c := Real.exp_pos _

omit [LinearOrder ι] [Fintype ι] in
@[simp] theorem interpolatedCycleMultiplier_zero (a : Equiv.Perm ι → ℝ) (c : Equiv.Perm ι) :
    interpolatedCycleMultiplier a 0 c = 1 := by simp [interpolatedCycleMultiplier]

omit [LinearOrder ι] [Fintype ι] in
theorem interpolatedCycleMultiplier_one (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 < a c)
    (c : Equiv.Perm ι) : interpolatedCycleMultiplier a 1 c = a c := by
  simp [interpolatedCycleMultiplier, Real.exp_log (ha c)]

theorem cycleMultiplier_interpolated (a : Equiv.Perm ι → ℝ) (t : ℝ) (σ : Equiv.Perm ι) :
    cycleMultiplier (interpolatedCycleMultiplier a t) σ =
      Real.exp (t * ∑ c ∈ σ.cycleFactorsFinset, Real.log (a c)) := by
  unfold cycleMultiplier interpolatedCycleMultiplier
  rw [← Real.exp_sum, ← Finset.mul_sum]

theorem interpolatedPartition_eq_expPartition (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ) :
    weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J =
      expPartition (cycleConfigurationBase S τ z J)
        (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t := by
  rw [weightedCyclePartition_eq_config_sum]
  simp_rw [cycleMultiplier_interpolated]
  rfl

theorem interpolatedFeatureProbability_eq_markedRatio (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ) (c : Equiv.Perm ι) :
    featureProbability (cycleConfigurationBase S τ z J)
      (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c)))
      (cycleConfigurationFeatures J) t c =
      markedCyclePartition S τ z (interpolatedCycleMultiplier a t) J c /
        weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J := by
  classical
  unfold featureProbability partitionProbability
  rw [← interpolatedPartition_eq_expPartition S τ z a J t,
    markedCyclePartition_eq_config_sum]
  simp_rw [cycleMultiplier_interpolated]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : c ∈ ω.2.1.cycleFactorsFinset <;> simp [hc, featureLogSum, cycleConfigurationFeatures]

end EllipticLaw
