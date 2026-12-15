module

public import EllipticLaw.Section4.FockBrownComparisons
public import EllipticLaw.Section4.ScalarPermanentCriterion
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Rotation invariance and the scalar pressure criterion for the constructed zero-field Brown laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem complex_unit_mul_measurePreserving {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ => u * z) (volume : Measure ℂ) volume := by
  have hu0 : u ≠ 0 := by intro h; simpa [h] using hu
  let f : ℂ →ₗᵢ[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun z => u * z
          map_add' := mul_add u
          map_smul' := fun r z => mul_smul_comm r u z }
      norm_map' := fun z => by
        change ‖u * z‖ = ‖z‖
        rw [norm_mul, hu, one_mul] }
  have hf : Function.Surjective f := by
    intro z
    refine ⟨u⁻¹ * z, ?_⟩
    exact mul_inv_cancel_left₀ hu0 z
  exact (LinearIsometryEquiv.ofSurjective f hf).measurePreserving

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockZeroHeight_zeroField_unit_rotation (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    fockZeroHeightLogPotentialRepresentative S (fun _ => 0) (u * z) =
      fockZeroHeightLogPotentialRepresentative S (fun _ => 0) z := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS (fun _ => 0)]
  have hq : diagonalActivity (fun _ : ι => 0) (u * z) = diagonalActivity (fun _ : ι => 0) z := by
    funext i
    simp only [diagonalActivity, sub_zero, norm_mul, hu, one_mul]
  unfold dysonProfilePotential
  simp only [hq]

theorem fockBrownMeasure_zeroField_rotationInvariant (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    RotationInvariant (fockBrownMeasure S hS (fun _ => 0) : Measure ℂ) := by
  apply rotationInvariant_of_ae_radial_potential_of_logmoment _ (fockBrownMeasure_logMoment S hS (fun _ => 0))
  intro u hu
  have hp := fockBrownMeasure_potential_ae S hS (fun _ => 0)
  have hpu := (complex_unit_mul_measurePreserving hu).quasiMeasurePreserving.ae hp
  filter_upwards [hp, hpu] with z hz hzu
  rw [← hzu, ← hz]
  exact fockZeroHeight_zeroField_unit_rotation S hS hu z

theorem fockBrown_scalar_permanent_criterion (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν)) ↔
      ∃ H : ℝ → ℝ, ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t)) :=
  scalar_permanent_pressure_criterion S hRows
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0))
    (fun n => fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n))
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (fun _ => 0))
    (permanentPressure_fockBrown_tendsto S hDiff (row_tails_imply_bounded_log_row_average S hRows) (fun _ _ => 0))

theorem fockBrown_scalar_limit_identifies_radial_law (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (H : ℝ → ℝ) (hLimit : ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (H t))) :
    ∃ ν : ProbabilityMeasure ℂ,
      Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) ∧
      RotationInvariant (ν : Measure ℂ) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖^2)) ν ∧ H = radialLogPressure ν ∧
      (∀ q : ℝ, 0 < q → (ν : Measure ℂ).real {w : ℂ | ‖w‖^2 ≤ q} =
        derivWithin H (Set.Ici (Real.log q)) (Real.log q)) ∧
      Tendsto (fun q : ℝ => derivWithin H (Set.Ici (Real.log q)) (Real.log q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ν : Measure ℂ).real {0})) :=
  scalar_permanent_limit_identifies_radial_law S hRows
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0))
    (fun n => fockBrownMeasure_zeroField_rotationInvariant (S.S n) (S.nonneg n))
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (fun _ => 0))
    (permanentPressure_fockBrown_tendsto S hDiff (row_tails_imply_bounded_log_row_average S hRows) (fun _ _ => 0)) H hLimit

end EllipticLaw.Section4
