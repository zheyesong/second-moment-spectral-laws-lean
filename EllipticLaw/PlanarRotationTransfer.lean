module

public import EllipticLaw.Appendix.PlanarRotation
public import EllipticLaw.Appendix.PlanarSpectralPotential

/-! # Returning a planar potential limit from horizontal to complex covariance -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ae_planar_normalizedLogDet_inverse_rotation (τ : ℂ)
    (M : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => normalizedLogDet (horizontalRotationFactor τ • M n) z) atTop
        (nhds (horizontalEllipticPotential ‖τ‖ z))) :
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => normalizedLogDet (M n) z) atTop
      (nhds (∫ v, Real.log ‖z - v‖ ∂ellipticMeasure τ)) := by
  have hh := (unitComplexRotation_preserves_volume (horizontalRotationFactor τ)
    (horizontalRotationFactor_norm τ)).quasiMeasurePreserving.ae h
  filter_upwards [hh] with z hz
  rw [elliptic_potential_eq_horizontal_rotated]
  simpa only [normalizedLogDet_rotation _ (horizontalRotationFactor_norm τ)] using! hz

theorem ae_planar_empirical_potential_inverse_rotation (τ : ℂ)
    (M : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => normalizedLogDet (horizontalRotationFactor τ • M n) z) atTop
        (nhds (horizontalEllipticPotential ‖τ‖ z))) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => ∫ v, Real.log ‖z - v‖ ∂empiricalEigenvalueMeasure (M n)) atTop
        (nhds (∫ v, Real.log ‖z - v‖ ∂ellipticMeasure τ)) :=
  ae_empirical_potential_convergence_of_normalizedLogDet M _
    (ae_planar_normalizedLogDet_inverse_rotation τ M h)

end EllipticLaw
