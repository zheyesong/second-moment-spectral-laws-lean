module

public import EllipticLaw.Section5.RadialKernelActivity
public import EllipticLaw.Section5.StochasticBrownLaw
public import EllipticLaw.Appendix.DiskLogKernel

/-! # Circular laws of every nonnegative radius, with a point mass at radius zero -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def circularRadiusLaw (r : ℝ) : ProbabilityMeasure ℂ :=
  if h : 0 < r then ⟨diskProbabilityMeasure r, diskProbabilityMeasure_probability h⟩
    else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℂ)

theorem circularRadiusLaw_zero : circularRadiusLaw 0 = (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℂ) := by
  simp [circularRadiusLaw]

theorem circularRadiusLaw_positive {r : ℝ} (hr : 0 < r) :
    (circularRadiusLaw r : Measure ℂ) = diskProbabilityMeasure r := by
  simp only [circularRadiusLaw, dif_pos hr]
  rfl

theorem circularRadiusLaw_ae_norm_le {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ w ∂(circularRadiusLaw r : Measure ℂ), ‖w‖ ≤ r := by
  by_cases hp : 0 < r
  · rw [circularRadiusLaw_positive hp]
    filter_upwards [ae_diskProbabilityMeasure_mem_ball r] with w hw
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < r).le
  · have he : r = 0 := le_antisymm (le_of_not_gt hp) hr
    subst r
    rw [circularRadiusLaw_zero]
    simp

theorem circularRadiusLaw_log_kernel_integrable (r : ℝ) (z : ℂ) :
    Integrable (fun w : ℂ => Real.log ‖z - w‖) (circularRadiusLaw r) := by
  by_cases hp : 0 < r
  · rw [circularRadiusLaw_positive hp]
    unfold diskProbabilityMeasure
    apply Integrable.smul_measure _
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr
        (by positivity : 0 < Real.pi * r ^ 2))
    · have h := log_norm_sub_integrableOn_ball z r
      change Integrable (fun w : ℂ => Real.log ‖w - z‖) (volume.restrict (Metric.ball 0 r)) at h
      simpa only [norm_sub_rev] using h
  · simp only [circularRadiusLaw, dif_neg hp]
    change Integrable (fun w : ℂ => Real.log ‖z - w‖) (Measure.dirac 0)
    exact integrable_dirac (by simp)

theorem circularRadiusLaw_potential_positive {r : ℝ} (hr : 0 < r) (z : ℂ) :
    measureLogPotential (circularRadiusLaw r) z = diskLogPotential r z := by
  rw [circularRadiusLaw_positive hr]
  change (∫ w, Real.log ‖z - w‖ ∂diskProbabilityMeasure r) = _
  rw [integral_diskProbabilityMeasure hr]
  unfold diskLogPotential
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun w => by dsimp only; rw [norm_sub_rev])

theorem circularRadiusLaw_potential_kernel {r : ℝ} (hr : 0 ≤ r) (z : ℂ) (hz : z ≠ 0) :
    measureLogPotential (circularRadiusLaw r) z = radialVariationalKernel (r ^ 2) (‖z‖ ^ 2) / 2 := by
  have hq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  by_cases hp : 0 < r
  · rw [circularRadiusLaw_potential_positive hp, diskLogPotential_formula hp]
    by_cases hNorm : ‖z‖ ≤ r
    · rw [if_pos hNorm]
      by_cases hEq : ‖z‖ = r
      · rw [hEq, radialVariationalKernel, if_pos le_rfl, Real.log_pow]
        field_simp
        <;> ring
      · have hLt : ‖z‖ < r := lt_of_le_of_ne hNorm hEq
        have hSq : ¬ r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        rw [radialVariationalKernel, if_neg hSq, Real.log_pow]
        ring
    · rw [if_neg hNorm]
      have hSq : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [radialVariationalKernel, if_pos hSq, Real.log_pow]
      ring
  · have he : r = 0 := le_antisymm (le_of_not_gt hp) hr
    subst r
    rw [circularRadiusLaw_zero]
    simp only [measureLogPotential, integral_dirac, sub_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), radialVariationalKernel_zero hq, Real.log_pow]
    change (∫ w : ℂ, Real.log ‖z - w‖ ∂Measure.dirac 0) = _
    rw [integral_dirac, sub_zero]
    ring

end EllipticLaw.Section5
