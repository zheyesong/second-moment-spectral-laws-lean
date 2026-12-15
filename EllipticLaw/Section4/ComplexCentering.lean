module

public import EllipticLaw.Section4.TranslatedDiniLaw
public import EllipticLaw.Section4.ComplexConvolution

/-! # Centering a planar law preserves its concentration and density bounds -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def complexMean (μ : Measure ℂ) : ℂ := ∫ z : ℂ, z ∂μ
def centerComplexValue (μ : Measure ℂ) (z : ℂ) : ℂ := z - complexMean μ
def centeredComplexLaw (μ : Measure ℂ) : Measure ℂ := μ.map (centerComplexValue μ)

theorem centerComplexValue_measurable (μ : Measure ℂ) : Measurable (centerComplexValue μ) := by
  unfold centerComplexValue
  fun_prop

instance centeredComplexLaw_probability (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centeredComplexLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (centerComplexValue_measurable μ).aemeasurable).mpr inferInstance

theorem centeredComplexLaw_concentration (μ : Measure ℂ) [IsProbabilityMeasure μ] (r : ℝ) :
    concentrationFunction (centeredComplexLaw μ) r = concentrationFunction μ r := by
  have he : centerComplexValue μ = fun z => -complexMean μ + z := by
    funext z
    unfold centerComplexValue
    ring
  rw [centeredComplexLaw, he, concentrationFunction_map_add_const]

theorem centeredComplexLaw_density_bound (μ : Measure ℂ) {D : ℝ≥0∞}
    (hD : μ ≤ D • (volume : Measure ℂ)) : centeredComplexLaw μ ≤ D • (volume : Measure ℂ) := by
  have hh := Measure.map_mono hD (centerComplexValue_measurable μ)
  have he : centerComplexValue μ = fun z => z + -complexMean μ := by
    funext z
    exact sub_eq_add_neg _ _
  have hv : (volume : Measure ℂ).map (centerComplexValue μ) = volume := by
    rw [he]
    exact map_add_right_eq_self volume (-complexMean μ)
  rw [Measure.map_smul _ (centerComplexValue_measurable μ).aemeasurable, hv] at hh
  exact hh

theorem centeredComplexLaw_memLp (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) : MemLp (fun z : ℂ => z) 2 (centeredComplexLaw μ) := by
  unfold centeredComplexLaw
  apply (memLp_map_measure_iff aestronglyMeasurable_id (centerComplexValue_measurable μ).aemeasurable).mpr
  exact hμ.sub (memLp_const _)

theorem centeredComplexLaw_centered (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) : (∫ z : ℂ, z ∂centeredComplexLaw μ) = 0 := by
  calc
    _ = ∫ z : ℂ, z - complexMean μ ∂μ := by
      unfold centeredComplexLaw centerComplexValue
      exact integral_map (f := fun z : ℂ => z) (centerComplexValue_measurable μ).aemeasurable (by fun_prop)
    _ = 0 := by
      rw [integral_sub (hμ.integrable (by norm_num)) (integrable_const _)]
      simp [complexMean]

theorem centeredComplexLaw_secondMoment (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂centeredComplexLaw μ) = (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) - ‖complexMean μ‖ ^ 2 := by
  calc
    _ = ∫ z : ℂ, ‖z - complexMean μ‖ ^ 2 ∂μ := by
      unfold centeredComplexLaw centerComplexValue
      exact integral_map (f := fun z : ℂ => ‖z‖ ^ 2) (centerComplexValue_measurable μ).aemeasurable (by fun_prop)
    _ = _ := complex_variance_identity hμ

theorem centeredComplexLaw_norm_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ᵐ z ∂μ, ‖z‖ ≤ B) : ∀ᵐ z ∂centeredComplexLaw μ, ‖z‖ ≤ 2 * B := by
  have hm : ‖complexMean μ‖ ≤ B := by
    simpa only [complexMean, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hB
  unfold centeredComplexLaw
  apply (ae_map_iff (centerComplexValue_measurable μ).aemeasurable (by measurability)).mpr
  filter_upwards [hB] with z hz
  exact (norm_sub_le z (complexMean μ)).trans (by linarith)

end EllipticLaw.Section4
