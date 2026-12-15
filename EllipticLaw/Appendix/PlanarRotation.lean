module

public import EllipticLaw.Appendix.HorizontalRotation
public import EllipticLaw.Appendix.EllipticPotentialIntegrability
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Rotation of planar area and of the target logarithmic potential -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def unitComplexRotation (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ c (unit_norm_complex_ne_zero hc)).restrictScalars ℝ
  norm_map' z := by simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul, norm_mul, hc, one_mul]

theorem unitComplexRotation_apply (c : ℂ) (hc : ‖c‖ = 1) (z : ℂ) :
    unitComplexRotation c hc z = c * z := rfl

theorem unitComplexRotation_preserves_volume (c : ℂ) (hc : ‖c‖ = 1) :
    MeasurePreserving (fun z : ℂ => c * z) volume volume :=
  (unitComplexRotation c hc).measurePreserving

theorem norm_sub_inverse_rotation {c : ℂ} (hc : ‖c‖ = 1) (z v : ℂ) :
    ‖z - c⁻¹ * v‖ = ‖c * z - v‖ := by
  have hc0 := unit_norm_complex_ne_zero hc
  calc
    _ = ‖c * (z - c⁻¹ * v)‖ := by rw [norm_mul, hc, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

theorem elliptic_potential_eq_horizontal_rotated (τ z : ℂ) :
    (∫ v, Real.log ‖z - v‖ ∂ellipticMeasure τ) =
      horizontalEllipticPotential ‖τ‖ (horizontalRotationFactor τ * z) := by
  rw [ellipticMeasure_eq_map_inverse_horizontalRotation]
  have hf : Measurable (fun v : ℂ => Real.log ‖z - v‖) := (measurable_const.sub measurable_id).norm.log
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp_rw [norm_sub_inverse_rotation (horizontalRotationFactor_norm τ)]
  rfl

theorem ellipticPotential_integrable {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    Integrable (fun v => Real.log ‖z - v‖) (ellipticMeasure τ) := by
  rw [ellipticMeasure_eq_map_inverse_horizontalRotation]
  have hf : Measurable (fun v : ℂ => Real.log ‖z - v‖) :=
    (measurable_const.sub measurable_id).norm.log
  apply (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr
  have hh := horizontalEllipticPotential_integrable (norm_nonneg τ) hτ
    (horizontalRotationFactor τ * z)
  simpa only [Function.comp_def, norm_sub_inverse_rotation (horizontalRotationFactor_norm τ)] using! hh

end EllipticLaw
