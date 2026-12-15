module

public import EllipticLaw.Section4.UnitComplexTail
public import EllipticLaw.Section4.ComplexVariancePositivity
public import EllipticLaw.Section4.BoundedDiskNoise

/-! # Actual bounded planar smoothings of conditional entry truncations -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def entryNoiseRadius (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem entryNoiseRadius_pos (m : ℕ) : 0 < entryNoiseRadius m := by
  unfold entryNoiseRadius
  positivity

theorem entryNoiseRadius_tendsto_zero : Tendsto entryNoiseRadius atTop (nhds 0) := by
  have hh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [entryNoiseRadius, Function.comp_def, Nat.cast_add, Nat.cast_one] using! hh

def entryTruncationLaw (L : CenteredUnitLaw) (m : ℕ) : Measure ℂ :=
  cond L.law (entryTruncationSet (m + 2))

instance entryTruncationLaw_probability (L : CenteredUnitLaw) (m : ℕ) : IsProbabilityMeasure (entryTruncationLaw L m) :=
  cond_isProbabilityMeasure (μ := L.law) (L.truncation_mass_ne_zero m)

theorem entryTruncationLaw_memLp (L : CenteredUnitLaw) (m : ℕ) :
    MemLp (fun z : ℂ => z) 2 (entryTruncationLaw L m) :=
  memLp_cond_of_memLp L.law _ (L.truncation_mass_ne_zero m) L.memLp

theorem entryTruncationLaw_norm_bound (L : CenteredUnitLaw) (m : ℕ) :
    ∀ᵐ z ∂entryTruncationLaw L m, ‖z‖ ≤ ((m + 2 : ℕ) : ℝ) :=
  ae_cond_mem (entryTruncationSet_measurable _)

theorem entryTruncationLaw_concentration (L : CenteredUnitLaw) (m : ℕ) (r : ℝ) :
    concentrationFunction (entryTruncationLaw L m) r ≤ 2 * concentrationFunction L.law r :=
  conditional_concentration_twice L.law _ (entryTruncationSet_measurable _)
    (by linarith [L.truncation_mass_three_quarters m]) r

def smoothedEntryLaw (L : CenteredUnitLaw) (m : ℕ) : Measure ℂ :=
  complexConvolution (entryTruncationLaw L m) (diskProbabilityMeasure (entryNoiseRadius m))

instance smoothedEntryLaw_probability (L : CenteredUnitLaw) (m : ℕ) : IsProbabilityMeasure (smoothedEntryLaw L m) := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  unfold smoothedEntryLaw
  infer_instance

theorem smoothedEntryLaw_memLp (L : CenteredUnitLaw) (m : ℕ) :
    MemLp (fun z : ℂ => z) 2 (smoothedEntryLaw L m) := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  exact complexConvolution_memLp _ _ (entryTruncationLaw_memLp L m) (diskProbabilityMeasure_memLp (entryNoiseRadius_pos m))

theorem smoothedEntryLaw_density_bound (L : CenteredUnitLaw) (m : ℕ) :
    smoothedEntryLaw L m ≤ diskNoiseDensity (entryNoiseRadius m) • (volume : Measure ℂ) := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  exact complexConvolution_density_bound _ _ (diskProbabilityMeasure_density_bound _)

theorem smoothedEntryLaw_norm_bound (L : CenteredUnitLaw) (m : ℕ) :
    ∀ᵐ z ∂smoothedEntryLaw L m, ‖z‖ ≤ ((m + 2 : ℕ) : ℝ) + entryNoiseRadius m := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  exact complexConvolution_norm_bound _ _ (entryTruncationLaw_norm_bound L m) (diskProbabilityMeasure_norm_bound _)

theorem smoothedEntryLaw_concentration (L : CenteredUnitLaw) (m : ℕ) (r : ℝ) :
    concentrationFunction (smoothedEntryLaw L m) r ≤ 2 * concentrationFunction L.law r := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  exact (complexConvolution_concentration _ _ r).trans (entryTruncationLaw_concentration L m r)

theorem smoothedEntryLaw_variance_pos (L : CenteredUnitLaw) (m : ℕ) :
    0 < complexVariance (smoothedEntryLaw L m) := by
  letI := complex_boundedDensity_noAtoms _ (smoothedEntryLaw_density_bound L m)
  exact complexVariance_pos _ (smoothedEntryLaw_memLp L m)

def normalizedSmoothedEntryLaw (L : CenteredUnitLaw) (m : ℕ) : CenteredUnitLaw :=
  centeredUnitLawOfComplexLaw (smoothedEntryLaw L m) (smoothedEntryLaw_memLp L m) (smoothedEntryLaw_variance_pos L m)

theorem normalizedSmoothedEntryLaw_concentration (L : CenteredUnitLaw) (m : ℕ) (r : ℝ) :
    concentrationFunction (normalizedSmoothedEntryLaw L m).law r ≤
      2 * concentrationFunction L.law (complexStdDev (smoothedEntryLaw L m) * r) := by
  change concentrationFunction (normalizedComplexLaw (smoothedEntryLaw L m)) r ≤ _
  rw [normalizedComplexLaw_concentration _ (smoothedEntryLaw_variance_pos L m)]
  exact smoothedEntryLaw_concentration L m _

theorem normalizedSmoothedEntryLaw_bounded (L : CenteredUnitLaw) (m : ℕ) :
    ∃ B : ℝ, ∀ᵐ z ∂(normalizedSmoothedEntryLaw L m).law, ‖z‖ ≤ B :=
  ⟨_, normalizedComplexLaw_norm_bound _ (smoothedEntryLaw_norm_bound L m) (smoothedEntryLaw_variance_pos L m)⟩

theorem normalizedSmoothedEntryLaw_boundedDensity (L : CenteredUnitLaw) (m : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ (normalizedSmoothedEntryLaw L m).law ≤ D • (volume : Measure ℂ) := by
  refine ⟨_, ENNReal.mul_ne_top (diskNoiseDensity_ne_top (entryNoiseRadius_pos m)) ENNReal.ofReal_ne_top,
    normalizedComplexLaw_density_bound _ (smoothedEntryLaw_density_bound L m) (smoothedEntryLaw_variance_pos L m)⟩

end EllipticLaw.Section4
