module

public import EllipticLaw.Appendix.DiskKernelTestDuality
public import EllipticLaw.Appendix.DiskAverageTestBound

/-! # Smoothed measure test integrals are local linear functionals of potentials -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem compact_measure_smoothed_test_potential_identity (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) {R : ℝ} (hR : 0 < R)
    (hlog : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) μ)
    (φ : ℂ → ℝ) (hφ : Continuous φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    (∫ w, diskKernelSmoothTest R φ w ∂μ) =
      (4 / (Real.pi * R ^ 2)) * ∫ z : ℂ,
        φ z * (diskAverage R (measureLogPotential μ) z - measureLogPotential μ z) := by
  rw [← diskKernel_test_duality μ hR φ hφ hM]
  simp_rw [compact_measure_log_smoothing_identity μ hB hR _ (hlog _)]
  rw [← integral_const_mul]
  congr 1
  funext z
  ring

theorem compact_measure_smoothed_test_difference (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B C : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) (hC : ∀ᵐ w ∂ν, ‖w‖ ≤ C)
    {R : ℝ} (hR : 0 < R)
    (hlogμ : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) μ)
    (hlogν : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) ν)
    (φ : ℂ → ℝ) (hφ : Continuous φ) (T M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0) :
    (∫ w, diskKernelSmoothTest R φ w ∂μ) - (∫ w, diskKernelSmoothTest R φ w ∂ν) =
      (4 / (Real.pi * R ^ 2)) * ∫ z : ℂ, φ z *
        (diskAverage R (measureLogPotential μ - measureLogPotential ν) z -
          (measureLogPotential μ z - measureLogPotential ν z)) := by
  have hPμ := (diskAverage_compact_test_bound hR T M hM0 φ (measureLogPotential μ)
    hφ.measurable (measureLogPotential_measurable μ) hM hsupp
    (compact_measureLogPotential_local_integrable μ hB (T + R))).1
  have hPν := (diskAverage_compact_test_bound hR T M hM0 φ (measureLogPotential ν)
    hφ.measurable (measureLogPotential_measurable ν) hM hsupp
    (compact_measureLogPotential_local_integrable ν hC (T + R))).1
  rw [compact_measure_smoothed_test_potential_identity μ hB hR hlogμ φ hφ hM,
    compact_measure_smoothed_test_potential_identity ν hC hR hlogν φ hφ hM,
    ← mul_sub, ← integral_sub hPμ hPν]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have he := diskAverage_sub R (measureLogPotential μ) (measureLogPotential ν) z
    (compact_measureLogPotential_shift_integrable μ hB z R)
    (compact_measureLogPotential_shift_integrable ν hC z R)
  dsimp only
  rw [he]
  ring

end EllipticLaw
