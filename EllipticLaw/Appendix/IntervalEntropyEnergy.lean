module

public import EllipticLaw.Appendix.IntervalOscillationEnergy

/-! # Appendix A.5: entropy on a bounded interval from derivative energy -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem interval_supported_entropy_energy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A B : ℝ} (hAB : A ≤ B) (hsupport : ∀ᵐ x ∂μ, x ∈ Set.Icc A B)
    {f g : ℝ → ℝ} (hg : Continuous g) (hderiv : ∀ t, HasDerivAt f (g t) t) :
    Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ ∧
      functionalEntropy μ (fun x => f x ^ 2) ≤ 4 * (B - A) * ∫ t in Set.Icc A B, g t ^ 2 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB) hf.abs.continuousOn
  let Q := (B - A) * ∫ t in Set.Icc A B, g t ^ 2
  have hQ : 0 ≤ Q := mul_nonneg (sub_nonneg.mpr hAB) (integral_nonneg (fun _ => sq_nonneg _))
  have hmaxAE : ∀ᵐ x ∂μ, |f x| ≤ |f x0| := hsupport.mono (fun x hx => hmax hx)
  have hosc : ∀ᵐ x ∂μ, (|f x| - |f x0|) ^ 2 ≤ Q := by
    filter_upwards [hsupport] with x hx
    have habs := abs_abs_sub_abs_le_abs_sub (f x) (f x0)
    have hs := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr habs
    simp only [sq_abs] at hs
    exact hs.trans (interval_difference_square_energy hg hderiv hx hx0)
  have hh := functionalEntropy_square_range_bound μ hf.measurable (abs_nonneg (f x0)) hQ hmaxAE hosc
  refine ⟨hh.1, ?_⟩
  simpa only [Q, mul_assoc] using hh.2

def uniformBoundedInterval (A B : ℝ) : Measure ℝ := cond volume (Set.Icc A B)

theorem uniformBoundedInterval_probability {A B : ℝ} (hAB : A < B) :
    IsProbabilityMeasure (uniformBoundedInterval A B) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hAB)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem integral_uniformBoundedInterval (A B : ℝ) (hAB : A ≤ B) (g : ℝ → ℝ) :
    (∫ x, g x ∂uniformBoundedInterval A B) = (B - A)⁻¹ * ∫ x in Set.Icc A B, g x := by
  unfold uniformBoundedInterval ProbabilityTheory.cond
  rw [integral_smul_measure, Real.volume_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hAB), smul_eq_mul]

theorem uniformBoundedInterval_logSobolev {A B : ℝ} (hAB : A < B)
    {f g : ℝ → ℝ} (hg : Continuous g) (hderiv : ∀ t, HasDerivAt f (g t) t) :
    Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) (uniformBoundedInterval A B) ∧
      functionalEntropy (uniformBoundedInterval A B) (fun x => f x ^ 2) ≤
        4 * (B - A) ^ 2 * ∫ t, g t ^ 2 ∂uniformBoundedInterval A B := by
  let := uniformBoundedInterval_probability hAB
  have hs : ∀ᵐ x ∂uniformBoundedInterval A B, x ∈ Set.Icc A B := ae_cond_mem measurableSet_Icc
  obtain ⟨hi, hb⟩ := interval_supported_entropy_energy (uniformBoundedInterval A B) hAB.le hs hg hderiv
  refine ⟨hi, ?_⟩
  rw [integral_uniformBoundedInterval A B hAB.le]
  have he : 4 * (B - A) ^ 2 * ((B - A)⁻¹ * ∫ t in Set.Icc A B, g t ^ 2) =
      4 * (B - A) * ∫ t in Set.Icc A B, g t ^ 2 := by
    field_simp
  rw [he]
  exact hb

end EllipticLaw
