module

public import EllipticLaw.Appendix.CycleConfigurations

/-!
# Appendix A.1: differentiating the actual cycle partition

The logarithmic derivative is the sum of logarithmic cycle multipliers times
their normalized marked-partition weights. This is valid at every point where
the partition is nonzero; the matching deletion bounds ensure positivity away
from the focal segment for the full interpolation.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def cycleInterpolationSlope (S : Profile ι) (τ z : ℂ) (a : Equiv.Perm ι → ℝ)
    (J : Finset ι) (t : ℝ) : ℝ :=
  ∑ c : Equiv.Perm ι, Real.log (a c) *
    (markedCyclePartition S τ z (interpolatedCycleMultiplier a t) J c /
      weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J)

theorem cycleInterpolationSlope_eq_expSlope (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ) :
    cycleInterpolationSlope S τ z a J t =
      expPartitionSlope (cycleConfigurationBase S τ z J)
        (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t := by
  rw [expPartitionSlope_eq_features]
  simp_rw [interpolatedFeatureProbability_eq_markedRatio]
  rfl

theorem hasDerivAt_log_cycleInterpolation (S : Profile ι) (τ z : ℂ)
    (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ)
    (hZ : weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J ≠ 0) :
    HasDerivAt (fun u => Real.log (weightedCyclePartition S τ z (interpolatedCycleMultiplier a u) J))
      (cycleInterpolationSlope S τ z a J t) t := by
  have hzexp : expPartition (cycleConfigurationBase S τ z J)
      (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t ≠ 0 := by
    rw [← interpolatedPartition_eq_expPartition S τ z a J t]
    exact hZ
  have h := hasDerivAt_log_expPartition (cycleConfigurationBase S τ z J)
    (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t hzexp
  rw [← cycleInterpolationSlope_eq_expSlope S τ z a J t] at h
  have hfun : (fun u => Real.log (weightedCyclePartition S τ z (interpolatedCycleMultiplier a u) J)) =
      fun u => Real.log (expPartition (cycleConfigurationBase S τ z J)
        (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) u) := by
    funext u
    rw [interpolatedPartition_eq_expPartition S τ z a J u]
  rwa [← hfun] at h

theorem abs_cycleInterpolationSlope_le_marked (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (τ z : ℂ) (a : Equiv.Perm ι → ℝ) (J : Finset ι) (t : ℝ)
    (hZ : 0 < weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J) :
    |cycleInterpolationSlope S τ z a J t| ≤
      ∑ c : Equiv.Perm ι, |Real.log (a c)| *
        (markedCyclePartition S τ z (interpolatedCycleMultiplier a t) J c /
          weightedCyclePartition S τ z (interpolatedCycleMultiplier a t) J) := by
  have hzexp : 0 < expPartition (cycleConfigurationBase S τ z J)
      (featureLogSum (cycleConfigurationFeatures J) (fun c => Real.log (a c))) t := by
    rw [← interpolatedPartition_eq_expPartition S τ z a J t]
    exact hZ
  have h := abs_expPartitionSlope_le_features (cycleConfigurationBase S τ z J)
    (cycleConfigurationBase_nonneg S hS τ z J) (cycleConfigurationFeatures J)
    (fun c => Real.log (a c)) t hzexp
  rw [← cycleInterpolationSlope_eq_expSlope S τ z a J t] at h
  simp_rw [interpolatedFeatureProbability_eq_markedRatio] at h
  exact h

omit [LinearOrder ι] [Fintype ι] in
theorem interpolatedCycleMultiplier_le_max (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 < a c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : Equiv.Perm ι) :
    interpolatedCycleMultiplier a t c ≤ max 1 (a c) := by
  unfold interpolatedCycleMultiplier
  by_cases hlog : 0 ≤ Real.log (a c)
  · have hm : t * Real.log (a c) ≤ Real.log (a c) := by nlinarith [ht.2]
    exact ((Real.exp_le_exp.mpr hm).trans_eq (Real.exp_log (ha c))).trans (le_max_right _ _)
  · have hm : t * Real.log (a c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_ge hlog)
    exact ((Real.exp_le_exp.mpr hm).trans_eq Real.exp_zero).trans (le_max_left _ _)

omit [LinearOrder ι] [Fintype ι] in
theorem abs_log_interpolatedCycleMultiplier_le (a : Equiv.Perm ι → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : Equiv.Perm ι) :
    |Real.log (interpolatedCycleMultiplier a t c)| ≤ |Real.log (a c)| := by
  rw [interpolatedCycleMultiplier, Real.log_exp, abs_mul, abs_of_nonneg ht.1]
  nlinarith [abs_nonneg (Real.log (a c)), ht.2]

theorem log_weightedPartition_interpolation_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (a : Equiv.Perm ι → ℝ) (ha : ∀ c, 0 < a c) (J : Finset ι) {M : ℝ}
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, |cycleInterpolationSlope S (ρ : ℂ) z a J t| ≤ M) :
    |Real.log (weightedCyclePartition S (ρ : ℂ) z a J) -
      Real.log (weightedCyclePartition S (ρ : ℂ) z (fun _ => 1) J)| ≤ M := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hasDerivAt_log_cycleInterpolation S (ρ : ℂ) z a J t
      (ne_of_gt (weightedCyclePartition_pos_off_segment S hS hsym hrow ρ hρ hz
        (interpolatedCycleMultiplier a t) (fun c => (interpolatedCycleMultiplier_pos a t c).le) J))).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht)
  have h1 : interpolatedCycleMultiplier a 1 = a := funext (interpolatedCycleMultiplier_one a ha)
  have h0 : interpolatedCycleMultiplier a 0 = (fun _ => 1) := funext (interpolatedCycleMultiplier_zero a)
  simpa only [Real.norm_eq_abs, h1, h0] using h

end EllipticLaw
