module

public import EllipticLaw.Appendix.EllipseStretch
public import EllipticLaw.Appendix.DiskProbabilityMeasure

/-! # Exact ellipse area and its normalized disk-stretch representation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipse_area {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (volume : Measure ℂ) (ellipse ρ) = ENNReal.ofReal (Real.pi*(1-ρ^2)) := by
  have hDet : 0 < 1-ρ^2 := by nlinarith
  rw [← ellipseStretch_image_ball hρ hρ1,Measure.addHaar_image_linearMap volume,ellipseStretch_determinant,
    abs_of_pos hDet,complex_volume_ball_eq_ofReal (by norm_num : (0:ℝ) ≤ 1)]
  norm_num only [one_pow,mul_one]
  rw [← ENNReal.ofReal_mul hDet.le,mul_comm]

theorem ellipse_measure_map_disk {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (diskProbabilityMeasure 1).map (ellipseStretch ρ) = horizontalEllipticMeasure ρ := by
  have hDet : 0 < 1-ρ^2 := by nlinarith
  have hf : Measurable (ellipseStretch ρ) := (ellipseStretch ρ).continuous_of_finiteDimensional.measurable
  have hMap : (volume : Measure ℂ).map (ellipseStretch ρ) =
      (ENNReal.ofReal (1-ρ^2))⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [ellipseStretch_determinant]; exact hDet.ne'),
      ellipseStretch_determinant,abs_of_pos (inv_pos.mpr hDet),ENNReal.ofReal_inv_of_pos hDet]
  unfold diskProbabilityMeasure horizontalEllipticMeasure
  rw [Measure.map_smul _ hf.aemeasurable,← ellipseStretch_preimage_ellipse hρ hρ1,
    ← Measure.restrict_map hf (ellipse_isOpen ρ).measurableSet,hMap,Measure.restrict_smul,smul_smul,ellipse_area hρ hρ1]
  norm_num only [one_pow,mul_one]
  rw [ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]

theorem horizontalEllipticPotential_eq_disk_stretch {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    horizontalEllipticPotential ρ z = ∫ u, Real.log ‖z-ellipseStretch ρ u‖ ∂diskProbabilityMeasure 1 := by
  unfold horizontalEllipticPotential
  rw [← ellipse_measure_map_disk hρ hρ1,integral_map
    (ellipseStretch ρ).continuous_of_finiteDimensional.measurable.aemeasurable
    (by fun_prop : Measurable (fun w : ℂ => Real.log ‖z-w‖)).aestronglyMeasurable]

end EllipticLaw
