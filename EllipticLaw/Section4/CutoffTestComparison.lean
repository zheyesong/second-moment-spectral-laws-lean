module

public import EllipticLaw.Section4.CompactPotentialTestBound

/-! # Truncating bounded tests with a common disk cutoff -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def cutoffDeficit (ν : Measure ℂ) (T : ℝ) : ℝ := 1 - ∫ z, compactDiskCutoff T z ∂ν

theorem compactDiskCutoff_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν] (T : ℝ) :
    Integrable (compactDiskCutoff T) ν := by
  apply bounded_real_function_integrable ν _ (continuous_compactDiskCutoff T).measurable 1
  intro z
  rw [abs_of_nonneg (compactDiskCutoff_nonneg T z)]
  exact compactDiskCutoff_le_one T z

theorem cutoffDeficit_nonneg (ν : Measure ℂ) [IsProbabilityMeasure ν] (T : ℝ) : 0 ≤ cutoffDeficit ν T := by
  have hh := integral_mono (compactDiskCutoff_integrable ν T) (integrable_const (1 : ℝ))
    (compactDiskCutoff_le_one T)
  simp only [integral_const, probReal_univ, one_smul] at hh
  exact sub_nonneg.mpr hh

theorem cutoffDeficit_eq_zero_of_norm_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {T : ℝ} (hT : ∀ᵐ z ∂ν, ‖z‖ ≤ T) : cutoffDeficit ν T = 0 := by
  have he : (compactDiskCutoff T) =ᵐ[ν] (fun _ => (1 : ℝ)) :=
    hT.mono (fun z hz => compactDiskCutoff_eq_one hz)
  simp only [cutoffDeficit, integral_congr_ae he, integral_const, probReal_univ, one_smul, sub_self]

theorem probability_cutoff_test_error (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (T : ℝ) (f : BoundedLipschitzTest ℂ) :
    |(∫ z, f.1 z ∂ν) - ∫ z, f.1 z * compactDiskCutoff T z ∂ν| ≤ cutoffDeficit ν T := by
  let χ := compactDiskCutoff T
  have hχ := compactDiskCutoff_integrable ν T
  have hProd : Integrable (fun z => f.1 z * χ z) ν :=
    hχ.bdd_mul f.1.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ (fun z => f.1.norm_coe_le_norm z))
  have hMajor : Integrable (fun z => 1 - χ z) ν := (integrable_const (1 : ℝ)).sub hχ
  have hb (z : ℂ) : ‖f.1 z - f.1 z * χ z‖ ≤ 1 - χ z := by
    rw [show f.1 z - f.1 z * χ z = f.1 z * (1 - χ z) by ring,
      norm_mul, Real.norm_eq_abs (1 - χ z), abs_of_nonneg (sub_nonneg.mpr (compactDiskCutoff_le_one T z))]
    have hh := (f.1.norm_coe_le_norm z).trans f.2.1
    simpa only [one_mul] using! mul_le_mul_of_nonneg_right hh
      (sub_nonneg.mpr (compactDiskCutoff_le_one T z))
  have hNorm := norm_integral_le_integral_norm (μ := ν) (fun z => f.1 z - f.1 z * χ z)
  rw [integral_sub (f.1.integrable (μ := ν)) hProd] at hNorm
  have hh := integral_mono ((f.1.integrable (μ := ν)).sub hProd).norm hMajor hb
  rw [integral_sub (integrable_const _) hχ, integral_const, probReal_univ, one_smul] at hh
  exact hNorm.trans hh

theorem cutoff_test_triangle (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : ℝ) (f : BoundedLipschitzTest ℂ) {A D : ℝ}
    (hA : |(∫ z, f.1 z * compactDiskCutoff T z ∂μ) - ∫ z, f.1 z * compactDiskCutoff T z ∂ν| ≤ A)
    (hD : |(∫ z, compactDiskCutoff T z ∂μ) - ∫ z, compactDiskCutoff T z ∂ν| ≤ D) :
    |(∫ z, f.1 z ∂μ) - ∫ z, f.1 z ∂ν| ≤ 2 * cutoffDeficit ν T + A + D := by
  have h₁ := probability_cutoff_test_error μ T f
  have h₂ := probability_cutoff_test_error ν T f
  have hd := neg_le_abs ((∫ z, compactDiskCutoff T z ∂μ) - ∫ z, compactDiskCutoff T z ∂ν)
  have ht₁ := abs_sub_le (∫ z, f.1 z ∂μ) (∫ z, f.1 z * compactDiskCutoff T z ∂μ) (∫ z, f.1 z ∂ν)
  have ht₂ := abs_sub_le (∫ z, f.1 z * compactDiskCutoff T z ∂μ)
    (∫ z, f.1 z * compactDiskCutoff T z ∂ν) (∫ z, f.1 z ∂ν)
  rw [abs_sub_comm (∫ z, f.1 z * compactDiskCutoff T z ∂ν) (∫ z, f.1 z ∂ν)] at ht₂
  dsimp only [cutoffDeficit] at *
  linarith

end EllipticLaw.Section4
