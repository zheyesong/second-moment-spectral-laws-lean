module

public import EllipticLaw.Section4.ComplexCentering
public import EllipticLaw.Section4.ComplexScalingLaw

/-! # Exact centering and variance normalization of a planar law -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def complexVariance (μ : Measure ℂ) : ℝ := ∫ z : ℂ, ‖z - complexMean μ‖ ^ 2 ∂μ
def complexStdDev (μ : Measure ℂ) : ℝ := Real.sqrt (complexVariance μ)
def normalizeComplexValue (μ : Measure ℂ) (z : ℂ) : ℂ := (z - complexMean μ) / (complexStdDev μ : ℂ)
def normalizedComplexLaw (μ : Measure ℂ) : Measure ℂ := μ.map (normalizeComplexValue μ)

theorem complexVariance_nonneg (μ : Measure ℂ) : 0 ≤ complexVariance μ :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem complexStdDev_pos (μ : Measure ℂ) (hv : 0 < complexVariance μ) : 0 < complexStdDev μ :=
  Real.sqrt_pos.mpr hv

theorem normalizeComplexValue_measurable (μ : Measure ℂ) : Measurable (normalizeComplexValue μ) := by
  unfold normalizeComplexValue
  fun_prop

instance normalizedComplexLaw_probability (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (normalizedComplexLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (normalizeComplexValue_measurable μ).aemeasurable).mpr inferInstance

theorem normalizedComplexLaw_as_center_scale (μ : Measure ℂ) :
    normalizedComplexLaw μ = (centeredComplexLaw μ).map (fun z => ((complexStdDev μ : ℂ)⁻¹) * z) := by
  rw [centeredComplexLaw, Measure.map_map (by fun_prop) (centerComplexValue_measurable μ)]
  unfold normalizedComplexLaw
  congr 1
  funext z
  dsimp [normalizeComplexValue, centerComplexValue]
  rw [div_eq_mul_inv, mul_comm]

theorem normalizedComplexLaw_memLp (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) : MemLp (fun z : ℂ => z) 2 (normalizedComplexLaw μ) := by
  unfold normalizedComplexLaw
  apply (memLp_map_measure_iff aestronglyMeasurable_id (normalizeComplexValue_measurable μ).aemeasurable).mpr
  exact memLp_div_real_const (hμ.sub (memLp_const _)) _

theorem normalizedComplexLaw_centered (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) : (∫ z : ℂ, z ∂normalizedComplexLaw μ) = 0 := by
  calc
    _ = ∫ z : ℂ, (z - complexMean μ) / (complexStdDev μ : ℂ) ∂μ := by
      unfold normalizedComplexLaw normalizeComplexValue
      exact integral_map (f := fun z : ℂ => z) (normalizeComplexValue_measurable μ).aemeasurable (by fun_prop)
    _ = 0 := by
      rw [integral_div, integral_sub (hμ.integrable (by norm_num)) (integrable_const _)]
      simp [complexMean]

theorem normalizedComplexLaw_variance (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hv : 0 < complexVariance μ) : (∫ z : ℂ, ‖z‖ ^ 2 ∂normalizedComplexLaw μ) = 1 := by
  have hσ : 0 < complexStdDev μ := complexStdDev_pos μ hv
  calc
    _ = ∫ z : ℂ, ‖(z - complexMean μ) / (complexStdDev μ : ℂ)‖ ^ 2 ∂μ := by
      unfold normalizedComplexLaw normalizeComplexValue
      exact integral_map (f := fun z : ℂ => ‖z‖ ^ 2) (normalizeComplexValue_measurable μ).aemeasurable (by fun_prop)
    _ = complexVariance μ / complexStdDev μ ^ 2 := by
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, div_pow]
      exact integral_div _ _
    _ = 1 := by
      rw [complexStdDev, Real.sq_sqrt (complexVariance_nonneg μ), div_self hv.ne']

def centeredUnitLawOfComplexLaw (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) (hv : 0 < complexVariance μ) : CenteredUnitLaw where
  law := normalizedComplexLaw μ
  probability := inferInstance
  memLp := normalizedComplexLaw_memLp μ hμ
  centered := normalizedComplexLaw_centered μ hμ
  variance := normalizedComplexLaw_variance μ hv

theorem normalizedComplexLaw_concentration (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hv : 0 < complexVariance μ) (r : ℝ) :
    concentrationFunction (normalizedComplexLaw μ) r = concentrationFunction μ (complexStdDev μ * r) := by
  have hσ := complexStdDev_pos μ hv
  have hσC : (complexStdDev μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  rw [normalizedComplexLaw_as_center_scale, concentrationFunction_map_mul_const _ (inv_ne_zero hσC),
    centeredComplexLaw_concentration]
  congr 1
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, div_inv_eq_mul, mul_comm]

theorem normalizedComplexLaw_density_bound (μ : Measure ℂ) {D : ℝ≥0∞}
    (hD : μ ≤ D • (volume : Measure ℂ)) (hv : 0 < complexVariance μ) :
    normalizedComplexLaw μ ≤ (D * ENNReal.ofReal (complexStdDev μ ^ 2)) • (volume : Measure ℂ) := by
  have hσ := complexStdDev_pos μ hv
  have hh := real_scaled_complex_density_bound (centeredComplexLaw μ)
    (centeredComplexLaw_density_bound μ hD) (inv_ne_zero hσ.ne')
  have he : |((complexStdDev μ)⁻¹) ^ 2|⁻¹ = complexStdDev μ ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), inv_pow, inv_inv]
  rw [he] at hh
  rw [normalizedComplexLaw_as_center_scale, ← Complex.ofReal_inv]
  exact hh

theorem normalizedComplexLaw_norm_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (hv : 0 < complexVariance μ) :
    ∀ᵐ z ∂normalizedComplexLaw μ, ‖z‖ ≤ 2 * B / complexStdDev μ := by
  have hσ := complexStdDev_pos μ hv
  rw [normalizedComplexLaw_as_center_scale]
  apply (ae_map_iff (by fun_prop) (by measurability)).mpr
  filter_upwards [centeredComplexLaw_norm_bound μ hB] with z hz
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
  calc
    _ ≤ (complexStdDev μ)⁻¹ * (2 * B) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hσ.le)
    _ = _ := by ring

end EllipticLaw.Section4
