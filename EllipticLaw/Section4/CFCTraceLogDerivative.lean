module

public import EllipticLaw.Section4.SpectralLogDerivative

/-! # The height derivative of the actual CFC regularized trace-log -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem hasDerivAt_state_cfc_log_square_shift (φ : A →P[ℂ] ℂ) {X : A}
    (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun y : ℝ => (φ (cfc Real.log (X + algebraMap ℝ A (y^2)))).re)
      (2 * η * (φ (Ring.inverse (X + algebraMap ℝ A (η^2)))).re) η := by
  let μ := cfcStateSpectralMeasure φ hX.isSelfAdjoint
  have hf : Continuous (fun t : spectrum ℝ X => (t : ℝ)) := continuous_subtype_val
  have hf0 (t : spectrum ℝ X) : 0 ≤ (t : ℝ) := spectrum_nonneg_of_nonneg hX t.property
  have h := hasDerivAt_integral_log_square_shift μ (fun t => (t : ℝ)) hf hf0 hη
  have hInv := cfc_state_inverse_shift_integral φ hX (sq_pos_of_pos hη)
  change (φ (Ring.inverse (X + algebraMap ℝ A (η^2)))).re =
    ∫ t : spectrum ℝ X, 1 / ((t : ℝ) + η^2) ∂μ at hInv
  rw [← hInv] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hη] with y hy
  exact cfc_state_log_shift_integral φ hX (sq_pos_of_pos hy)

/-- Half the trace-log has the usual eta-times-resolvent derivative. -/
theorem hasDerivAt_half_state_cfc_log_square_shift (φ : A →P[ℂ] ℂ) {X : A}
    (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun y : ℝ => (φ (cfc Real.log (X + algebraMap ℝ A (y^2)))).re / 2)
      (η * (φ (Ring.inverse (X + algebraMap ℝ A (η^2)))).re) η := by
  have h := (hasDerivAt_state_cfc_log_square_shift φ hX hη).div_const 2
  convert h using 1 <;> ring

end EllipticLaw.Section4
