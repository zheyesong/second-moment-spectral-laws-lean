module

public import EllipticLaw.Section4.DiskPotentialTail

/-! # Tightness of a comparison measure from its local pressure error -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_log_norm_eq_baseline {R : ℝ} (hR : 0 < R) :
    diskAverage R (fun z : ℂ => Real.log ‖z‖) 0 = diskLogBaseline R := by
  have hh := diskLogPotential_formula hR (0 : ℂ)
  simpa only [diskLogPotential, diskAverage, zero_add, sub_zero, norm_zero, if_pos hR.le,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, diskLogBaseline] using! hh

theorem disk_potential_pressure_difference_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    {R : ℝ} (hR : 0 < R) :
    diskAverage R (measureLogPotential ν) 0 - diskAverage R (permanentPressure S a) 0 ≤
      pressurePotentialDistance S a ν R / (Real.pi * R ^ 2) := by
  let E := Metric.ball (0 : ℂ) R
  let F := Metric.closedBall (0 : ℂ) R
  have hp := permanentPressure_integrableOn_ball S a hS R
  have hpF : IntegrableOn (permanentPressure S a) F :=
    (permanentPressure_integrableOn_ball S a hS (R + 1)).mono_set (Metric.closedBall_subset_ball (by linarith))
  have huF := compact_measureLogPotential_local_integrable ν hB R
  have hu : IntegrableOn (measureLogPotential ν) E := huF.mono_set Metric.ball_subset_closedBall
  have hNorm := norm_integral_le_integral_norm (μ := (volume : Measure ℂ).restrict E)
    (fun z => permanentPressure S a z - measureLogPotential ν z)
  rw [integral_sub hp hu] at hNorm
  simp only [Real.norm_eq_abs] at hNorm
  have hDiff : (∫ z in E, measureLogPotential ν z) - (∫ z in E, permanentPressure S a z) ≤
      ∫ z in E, |permanentPressure S a z - measureLogPotential ν z| := by
    have hh := neg_le_abs ((∫ z in E, permanentPressure S a z) - ∫ z in E, measureLogPotential ν z)
    linarith
  have hBig := integral_mono_measure
    (Measure.restrict_mono_set (volume : Measure ℂ) Metric.ball_subset_closedBall)
    (ae_of_all _ (fun z => abs_nonneg (permanentPressure S a z - measureLogPotential ν z))) (hpF.sub huF).abs
  simp only [diskAverage, zero_add]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (hDiff.trans hBig) (by positivity)

theorem cutoffDeficit_pressure_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    {R : ℝ} (hR : 0 < R) :
    cutoffDeficit ν R ≤ 2 * (diskAverage R (permanentPressure S a) 0 - diskLogBaseline R +
      pressurePotentialDistance S a ν R / (Real.pi * R ^ 2)) := by
  have hh := cutoffDeficit_le_disk_potential_excess ν hB hR
  have hDiff := disk_potential_pressure_difference_bound S a hS ν hB hR
  linarith

end EllipticLaw.Section4
