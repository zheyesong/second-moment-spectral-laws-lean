module

public import EllipticLaw.Section4.AngleLogIntegrability

/-! # Unit rotations of an actual measure and its logarithmic potential -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def RotationInvariant (ν : Measure ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → Measure.map (fun w => u * w) ν = ν

theorem unit_rotation_measureLogPotential (ν : Measure ℂ) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    measureLogPotential (Measure.map (fun w => u * w) ν) z = measureLogPotential ν (u⁻¹ * z) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  unfold measureLogPotential
  rw [integral_map_of_stronglyMeasurable (by fun_prop : Measurable (fun w : ℂ => u * w))
    (by fun_prop : Measurable (fun w : ℂ => Real.log ‖z - w‖)).stronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all ν (fun w => by
    have he : z - u * w = u * (u⁻¹ * z - w) := by field_simp <;> ring
    change Real.log ‖z - u * w‖ = Real.log ‖u⁻¹ * z - w‖
    rw [he, norm_mul, hu, one_mul])

theorem RotationInvariant.potential_mul {ν : Measure ℂ} (hν : RotationInvariant ν)
    {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : measureLogPotential ν (u * z) = measureLogPotential ν z := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hh := unit_rotation_measureLogPotential ν hu (u * z)
  rw [hν u hu, inv_mul_cancel_left₀ hu0] at hh
  exact hh

theorem RotationInvariant.potential_circleMap {ν : Measure ℂ} (hν : RotationInvariant ν)
    (r θ : ℝ) : measureLogPotential ν (circleMap 0 r θ) = measureLogPotential ν (r : ℂ) := by
  let u := circleMap 0 1 θ
  have hu : ‖u‖ = 1 := by simp only [u, norm_circleMap_zero, abs_one]
  have he : circleMap 0 r θ = u * (r : ℂ) := by simp only [u, circleMap_zero, Complex.ofReal_one, one_mul]; ring
  rw [he]
  exact hν.potential_mul hu _

theorem RotationInvariant.potential_eq_radial_log_average {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {r : ℝ} (hr : 0 < r) :
    measureLogPotential ν (r : ℂ) = ∫ w, Real.log (max r ‖w‖) ∂ν := by
  have hh := circle_average_measure_potential ν hB hr
  have hConst : (fun θ => measureLogPotential ν (circleMap 0 r θ)) =
      (fun _ : ℝ => measureLogPotential ν (r : ℂ)) := funext (hν.potential_circleMap r)
  rw [hConst, integral_const, probReal_univ, one_smul] at hh
  exact hh

end EllipticLaw.Section4
