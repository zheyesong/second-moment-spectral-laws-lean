module

public import EllipticLaw.Section4.SmoothedEntryCoupling

/-! # The smoothing mean and variance converge to those of the original entries -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem smoothedEntryOriginal_secondMoment (L : CenteredUnitLaw) (m : ℕ) :
    (∫ p, ‖smoothedEntryOriginal p‖ ^ 2 ∂smoothedEntryBaseMeasure L m) = 1 :=
  (integral_comp_measurePreserving (smoothedEntryOriginal_measurePreserving L m) L.square_integrable.aestronglyMeasurable).trans L.variance

theorem smoothedEntryLaw_secondMoment_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => ∫ z : ℂ, ‖z‖ ^ 2 ∂smoothedEntryLaw L m) atTop (nhds 1) := by
  have hF : ∀ᶠ m in atTop, MemLp smoothedEntryOriginal 2 (smoothedEntryBaseMeasure L m) :=
    Filter.Eventually.of_forall (smoothedEntryOriginal_memLp L)
  have hG : ∀ᶠ m in atTop, MemLp (smoothedEntryValue m) 2 (smoothedEntryBaseMeasure L m) :=
    Filter.Eventually.of_forall (smoothedEntryValue_memLp L)
  have hA : Tendsto (fun m => ∫ p, ‖smoothedEntryOriginal p‖ ^ 2 ∂smoothedEntryBaseMeasure L m) atTop (nhds 1) := by
    simpa only [smoothedEntryOriginal_secondMoment] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
  have hh := second_moment_tendsto_of_mean_square (smoothedEntryBaseMeasure L)
    (fun _ => smoothedEntryOriginal) smoothedEntryValue hF hG hA (smoothedEntryMeanSquare_tendsto_zero L)
  have he (m : ℕ) : (∫ p, ‖smoothedEntryValue m p‖ ^ 2 ∂smoothedEntryBaseMeasure L m) =
      ∫ z : ℂ, ‖z‖ ^ 2 ∂smoothedEntryLaw L m :=
    integral_comp_measurePreserving (smoothedEntryValue_measurePreserving L m)
      (memLp_norm_square_integrable (smoothedEntryLaw_memLp L m)).aestronglyMeasurable
  simpa only [he] using hh

theorem entryTruncationLaw_mean_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => complexMean (entryTruncationLaw L m)) atTop (nhds 0) := by
  have hh := L.truncation_mean_tendsto.comp (tendsto_add_atTop_nat 2)
  simpa only [complexMean, entryTruncationLaw, Function.comp_def] using hh

theorem diskNoise_mean_tendsto_zero :
    Tendsto (fun m => complexMean (diskProbabilityMeasure (entryNoiseRadius m))) atTop (nhds 0) := by
  apply (tendsto_zero_iff_norm_tendsto_zero).mpr
  exact squeeze_zero (fun m => norm_nonneg _)
    (fun m => diskProbabilityMeasure_mean_norm_le (entryNoiseRadius_pos m)) entryNoiseRadius_tendsto_zero

theorem smoothedEntryLaw_mean_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => complexMean (smoothedEntryLaw L m)) atTop (nhds 0) := by
  have hh := (entryTruncationLaw_mean_tendsto L).add diskNoise_mean_tendsto_zero
  simp only [add_zero] at hh
  have he (m : ℕ) : complexMean (smoothedEntryLaw L m) =
      complexMean (entryTruncationLaw L m) + complexMean (diskProbabilityMeasure (entryNoiseRadius m)) := by
    letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
    exact complexConvolution_mean _ _ ((entryTruncationLaw_memLp L m).integrable (by norm_num))
      ((diskProbabilityMeasure_memLp (entryNoiseRadius_pos m)).integrable (by norm_num))
  simp_rw [he]
  exact hh

theorem smoothedEntryLaw_variance_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => complexVariance (smoothedEntryLaw L m)) atTop (nhds 1) := by
  have hh := (smoothedEntryLaw_secondMoment_tendsto L).sub ((smoothedEntryLaw_mean_tendsto L).norm.pow 2)
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hh
  have he (m : ℕ) : complexVariance (smoothedEntryLaw L m) =
      (∫ z : ℂ, ‖z‖ ^ 2 ∂smoothedEntryLaw L m) - ‖complexMean (smoothedEntryLaw L m)‖ ^ 2 :=
    complex_variance_identity (smoothedEntryLaw_memLp L m)
  simp_rw [he]
  exact hh

theorem smoothedEntryLaw_stdDev_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => complexStdDev (smoothedEntryLaw L m)) atTop (nhds 1) := by
  simpa only [complexStdDev, Real.sqrt_one] using! (smoothedEntryLaw_variance_tendsto L).sqrt

theorem normalizedSmoothedEntryLaw_eventually_concentration (L : CenteredUnitLaw) :
    ∀ᶠ m in atTop, ∀ r : ℝ, 0 ≤ r →
      concentrationFunction (normalizedSmoothedEntryLaw L m).law r ≤ 2 * concentrationFunction L.law (2 * r) := by
  have hh := (smoothedEntryLaw_stdDev_tendsto L).eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hh] with m hm
  intro r hr
  exact (normalizedSmoothedEntryLaw_concentration L m r).trans
    (mul_le_mul_of_nonneg_left (concentrationFunction_monotone L.law (mul_le_mul_of_nonneg_right hm.le hr)) (by norm_num))

end EllipticLaw.Section4
