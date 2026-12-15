module

public import EllipticLaw.Section3GeneralRegularization
public import EllipticLaw.Appendix.RegularizedRotation
public import EllipticLaw.Appendix.PlanarRotation

/-! # Expected-potential conclusions in the original complex-covariance coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def rotatedFocalSegment (τ : ℂ) : Set ℂ :=
  (fun z => horizontalRotationFactor τ*z) ⁻¹' focalSegment ‖τ‖

theorem rotatedFocalSegment_volume_zero (τ : ℂ) : volume (rotatedFocalSegment τ)=0 := by
  have hm : MeasurableSet (focalSegment ‖τ‖) := by
    unfold focalSegment
    measurability
  have hh := (unitComplexRotation_preserves_volume (horizontalRotationFactor τ)
    (horizontalRotationFactor_norm τ)).measure_preimage hm.nullMeasurableSet
  exact hh.trans (focalSegment_volume_zero ‖τ‖)

theorem expected_complexPotential_tendsto_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (z : ℂ) (hz : z∉rotatedFocalSegment P.tau) :
    Tendsto (fun n => ∫ ω,
      |normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z-
        (∫ v, Real.log ‖z-v‖ ∂ellipticMeasure P.tau)| ∂sampleMeasure P D (n+1))
      atTop (nhds 0) := by
  let c := horizontalRotationFactor P.tau
  have hc : ‖c‖=1 := horizontalRotationFactor_norm P.tau
  let PR := P.rotate c hc
  let DR := D.rotate c hc
  have ht : PR.tau=(PR.rho:ℂ) := by
    rw [PairLaw.rotate_rho]
    exact P.horizontal_rotation_tau
  have hr : PR.rho=P.rho := PairLaw.rotate_rho P c hc
  have hz' : c*z∉focalSegment PR.rho := by
    rw [hr]
    exact hz
  have hlim := pointwiseExpectedPotential_proved PR DR S ht (c*z) hz'
  simp only [PR,DR,sampleMeasure_rotate,reciprocalMatrix_rotate,normalizedLogDet_rotation _ hc,
    PairLaw.rotate_rho] at hlim
  rw [elliptic_potential_eq_horizontal_rotated]
  exact hlim

theorem ae_expected_complexPotential_tendsto_proved (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) :
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => ∫ ω,
      |normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z-
        (∫ v, Real.log ‖z-v‖ ∂ellipticMeasure P.tau)| ∂sampleMeasure P D (n+1))
      atTop (nhds 0) := by
  have hne : ∀ᵐ z ∂(volume : Measure ℂ), z∉rotatedFocalSegment P.tau := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using! rotatedFocalSegment_volume_zero P.tau
  filter_upwards [hne] with z hz
  exact expected_complexPotential_tendsto_proved P D S z hz

theorem expected_complexRegularizedPotential_tendsto_proved
    (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => expectedRegularizedPotential (sampleMeasure P D (n+1))
      (fun ω => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) ω) η)
      atTop (nhds (ellipticDysonPotential P.rho (horizontalRotationFactor P.tau*z) η)) := by
  let c := horizontalRotationFactor P.tau
  have hc : ‖c‖=1 := horizontalRotationFactor_norm P.tau
  let PR := P.rotate c hc
  let DR := D.rotate c hc
  have ht : PR.tau=(PR.rho:ℂ) := by
    rw [PairLaw.rotate_rho]
    exact P.horizontal_rotation_tau
  have hr : PR.rho=P.rho := PairLaw.rotate_rho P c hc
  have hlim := expected_regularizedPotential_tendsto_proved PR DR ht S (c*z) hη
  unfold expectedRegularizedPotential at hlim ⊢
  simp only [PR,DR,sampleMeasure_rotate,reciprocalMatrix_rotate,regularizedLogDet_rotation _ hc,
    PairLaw.rotate_rho] at hlim
  exact hlim

end EllipticLaw
