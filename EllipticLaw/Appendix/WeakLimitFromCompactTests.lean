module

public import EllipticLaw.Appendix.BoundedTestIntegrals
public import EllipticLaw.Appendix.CompactDiskCutoff

/-! # Compact continuous tests suffice when the limiting probability law has compact support -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bounded_test_tendsto_of_compact_tests
    (μ : ℕ → Measure ℂ) (ν : Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hcompact : ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ w, φ w ∂μ n) atTop (nhds (∫ w, φ w ∂ν)))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ w, f w ∂μ n) atTop (nhds (∫ w, f w ∂ν)) := by
  let χ := compactDiskCutoff B
  have hχ : Continuous χ := continuous_compactDiskCutoff B
  have hχsupport : HasCompactSupport χ := hasCompactSupport_compactDiskCutoff B
  have hχ0 (z : ℂ) : 0 ≤ χ z := compactDiskCutoff_nonneg B z
  have hχ1 (z : ℂ) : χ z ≤ 1 := compactDiskCutoff_le_one B z
  have hχbound (z : ℂ) : |χ z| ≤ 1 := by rw [abs_of_nonneg (hχ0 z)]; exact hχ1 z
  have hχi (η : Measure ℂ) [IsProbabilityMeasure η] : Integrable χ η :=
    bounded_real_function_integrable η χ hχ.measurable 1 hχbound
  let φ : ℂ → ℝ := fun z => f z * χ z
  have hφ : Continuous φ := f.continuous.mul hχ
  have hφsupport : HasCompactSupport φ := hχsupport.mul_left
  have hφi (η : Measure ℂ) [IsProbabilityMeasure η] : Integrable φ η :=
    (hχi η).bdd_mul f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ (fun z => f.norm_coe_le_norm z))
  have hνχ : ∀ᵐ w ∂ν, χ w = 1 := hB.mono (fun w hw => compactDiskCutoff_eq_one hw)
  have hχν : (∫ w, χ w ∂ν) = 1 := by
    rw [integral_congr_ae hνχ]
    simp
  have hφν : (∫ w, φ w ∂ν) = ∫ w, f w ∂ν := by
    apply integral_congr_ae
    filter_upwards [hνχ] with w hw
    simp only [φ, hw, mul_one]
  have hχlim : Tendsto (fun n => ∫ w, χ w ∂μ n) atTop (nhds 1) := by
    simpa only [hχν] using! hcompact χ hχ hχsupport
  have hφlim : Tendsto (fun n => ∫ w, φ w ∂μ n) atTop (nhds (∫ w, f w ∂ν)) := by
    simpa only [hφν] using! hcompact φ hφ hφsupport
  have herr (η : Measure ℂ) [IsProbabilityMeasure η] :
      |(∫ w, f w ∂η) - ∫ w, φ w ∂η| ≤ ‖f‖ * (1 - ∫ w, χ w ∂η) := by
    have hfi : Integrable (fun w => f w) η := f.integrable (μ := η)
    have hmajor : Integrable (fun w => ‖f‖ * (1 - χ w)) η :=
      ((integrable_const (1 : ℝ)).sub (hχi η)).const_mul ‖f‖
    have hb (w : ℂ) : ‖f w - φ w‖ ≤ ‖f‖ * (1 - χ w) := by
      have he : f w - φ w = f w * (1 - χ w) := by dsimp only [φ]; ring
      rw [he, norm_mul, Real.norm_eq_abs (1 - χ w), abs_of_nonneg (sub_nonneg.mpr (hχ1 w))]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm w) (sub_nonneg.mpr (hχ1 w))
    have hn := norm_integral_le_integral_norm (fun w => f w - φ w) (μ := η)
    rw [integral_sub hfi (hφi η)] at hn
    have hh := integral_mono (hfi.sub (hφi η)).norm hmajor hb
    rw [integral_const_mul, integral_sub (integrable_const _) (hχi η), integral_const,
      probReal_univ, one_smul] at hh
    simpa only [Real.norm_eq_abs] using! hn.trans hh
  have hdiff : Tendsto (fun n => (∫ w, f w ∂μ n) - ∫ w, φ w ∂μ n) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hχlim).const_mul ‖f‖
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => herr (μ n)) (by simpa using! hh)
  simpa only [sub_add_cancel, zero_add] using! hdiff.add hφlim

end EllipticLaw
