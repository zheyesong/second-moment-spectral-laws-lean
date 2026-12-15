module

public import EllipticLaw.Section4.LipschitzDiskTests

/-! # Potential/test duality for every compactly supported probability measure

Pointwise logarithmic integrability is unnecessary: planar Fubini gives the
almost-everywhere integrability needed by the test identity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem compact_measure_log_integrable_ae (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) :
    ∀ᵐ z ∂(volume : Measure ℂ), Integrable (fun w => Real.log ‖z - w‖) μ := by
  have hCover : (⋃ n : ℕ, Metric.ball (0 : ℂ) (n : ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact Set.mem_iUnion.mpr ⟨n, by simpa only [Metric.mem_ball, dist_zero_right] using! hn⟩
  have hBalls : ∀ n : ℕ, ∀ᵐ z ∂((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) (n : ℝ))),
      Integrable (fun w => Real.log ‖z - w‖) μ := by
    intro n
    simpa only [zero_add] using! (compact_measure_log_kernel_prod_integrable μ hB 0 (n : ℝ)).prod_left_ae
  have hh := (ae_restrict_iUnion_iff (μ := (volume : Measure ℂ))
    (fun n : ℕ => Metric.ball (0 : ℂ) (n : ℝ))
    (fun z => Integrable (fun w => Real.log ‖z - w‖) μ)).mpr hBalls
  simpa only [hCover, Measure.restrict_univ] using! hh

theorem compact_measure_smoothed_test_potential (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) {R : ℝ} (hR : 0 < R)
    (φ : ℂ → ℝ) (hφ : Continuous φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    (∫ w, diskKernelSmoothTest R φ w ∂μ) = (4 / (Real.pi * R ^ 2)) *
      ∫ z : ℂ, φ z * (diskAverage R (measureLogPotential μ) z - measureLogPotential μ z) := by
  rw [← diskKernel_test_duality μ hR φ hφ hM, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [compact_measure_log_integrable_ae μ hB] with z hz
  rw [compact_measure_log_smoothing_identity μ hB hR z hz]
  ring

theorem compact_measure_smoothed_difference (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B C : ℝ} (hB : ∀ᵐ w ∂μ, ‖w‖ ≤ B) (hC : ∀ᵐ w ∂ν, ‖w‖ ≤ C)
    {R : ℝ} (hR : 0 < R) (φ : ℂ → ℝ) (hφ : Continuous φ)
    (T M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, |φ z| ≤ M)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0) :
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
  rw [compact_measure_smoothed_test_potential μ hB hR φ hφ hM,
    compact_measure_smoothed_test_potential ν hC hR φ hφ hM,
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

end EllipticLaw.Section4
