module

public import EllipticLaw.Section4.LogMomentPlanarKernel

/-! # Disk smoothing duality for unbounded laws with a positive logarithmic moment -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem logmoment_measure_log_integrable_ae (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    ∀ᵐ z ∂(volume : Measure ℂ), Integrable (fun w => Real.log ‖z - w‖) ν := by
  have hCover : (⋃ n : ℕ, Metric.ball (0 : ℂ) (n + 1 : ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact Set.mem_iUnion.mpr ⟨n, by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith⟩
  have hBalls : ∀ n : ℕ, ∀ᵐ z ∂((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) (n + 1 : ℝ))),
      Integrable (fun w => Real.log ‖z - w‖) ν := by
    intro n
    simpa only [zero_add] using!
      (logmoment_measure_log_kernel_prod_integrable ν hLog 0 (show 0 < (n + 1 : ℝ) by positivity)).prod_left_ae
  have hh := (ae_restrict_iUnion_iff (μ := (volume : Measure ℂ))
    (fun n : ℕ => Metric.ball (0 : ℂ) (n + 1 : ℝ))
    (fun z => Integrable (fun w => Real.log ‖z - w‖) ν)).mpr hBalls
  simpa only [hCover, Measure.restrict_univ] using! hh

theorem logmoment_measure_diskLogPotential_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (z : ℂ)
    {R : ℝ} (hR : 0 < R) : Integrable (fun w => diskLogPotential R (w - z)) ν := by
  have hh := (logmoment_measure_log_kernel_prod_integrable ν hLog z hR).integral_prod_left.div_const
    (Real.pi * R ^ 2)
  apply hh.congr
  apply ae_of_all
  intro w
  change ((∫ v in Metric.ball (0 : ℂ) R, Real.log ‖z + v - w‖) / (Real.pi * R ^ 2)) = _
  unfold diskLogPotential
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun v => by dsimp only; rw [show z + v - w = v - (w - z) by ring])

theorem diskAverage_logmoment_measureLogPotential (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (z : ℂ)
    {R : ℝ} (hR : 0 < R) :
    diskAverage R (measureLogPotential ν) z = ∫ w, diskLogPotential R (w - z) ∂ν := by
  have hi := logmoment_measure_log_kernel_prod_integrable ν hLog z hR
  have hSwap := integral_integral_swap (f := fun w v => Real.log ‖z + v - w‖) hi
  unfold diskAverage measureLogPotential
  rw [← hSwap, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  change ((∫ v in Metric.ball (0 : ℂ) R, Real.log ‖z + v - w‖) / (Real.pi * R ^ 2)) = _
  unfold diskLogPotential
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun v => by dsimp only; rw [show z + v - w = v - (w - z) by ring])

theorem logmoment_measure_log_smoothing_identity (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R) (z : ℂ)
    (hz : Integrable (fun w => Real.log ‖z - w‖) ν) :
    (∫ w, normalizedDiskLogKernel R (w - z) ∂ν) =
      (4 / (Real.pi * R ^ 2)) * (diskAverage R (measureLogPotential ν) z - measureLogPotential ν z) := by
  have hd := logmoment_measure_diskLogPotential_integrable ν hLog z hR
  have hz' : Integrable (fun w => Real.log ‖w - z‖) ν := by
    convert hz using 1
    funext w
    rw [norm_sub_rev]
  change (∫ w, (4 / (Real.pi * R ^ 2)) * diskLogSmoothingKernel R (w - z) ∂ν) = _
  rw [integral_const_mul]
  simp_rw [← diskLogPotential_sub_log_eq_kernel hR]
  rw [integral_sub hd hz', ← diskAverage_logmoment_measureLogPotential ν hLog z hR]
  congr 1
  congr 1
  unfold measureLogPotential
  apply integral_congr_ae
  exact ae_of_all ν (fun w => by dsimp only; rw [norm_sub_rev])

theorem logmoment_measure_smoothed_test_potential (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R)
    (φ : ℂ → ℝ) (hφ : Continuous φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    (∫ w, diskKernelSmoothTest R φ w ∂ν) = (4 / (Real.pi * R ^ 2)) *
      ∫ z : ℂ, φ z * (diskAverage R (measureLogPotential ν) z - measureLogPotential ν z) := by
  rw [← diskKernel_test_duality ν hR φ hφ hM, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [logmoment_measure_log_integrable_ae ν hLog] with z hz
  rw [logmoment_measure_log_smoothing_identity ν hLog hR z hz]
  ring

theorem logmoment_measure_smoothed_difference (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {R : ℝ} (hR : 0 < R) (φ : ℂ → ℝ) (hφ : Continuous φ)
    (T M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, |φ z| ≤ M)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0) :
    (∫ w, diskKernelSmoothTest R φ w ∂μ) - (∫ w, diskKernelSmoothTest R φ w ∂ν) =
      (4 / (Real.pi * R ^ 2)) * ∫ z : ℂ, φ z *
        (diskAverage R (measureLogPotential μ - measureLogPotential ν) z -
          (measureLogPotential μ z - measureLogPotential ν z)) := by
  have hPμ := (diskAverage_compact_test_bound hR T M hM0 φ (measureLogPotential μ)
    hφ.measurable (measureLogPotential_measurable μ) hM hsupp
    (logmoment_measureLogPotential_local_integrable μ hLogμ (T + R))).1
  have hPν := (diskAverage_compact_test_bound hR T M hM0 φ (measureLogPotential ν)
    hφ.measurable (measureLogPotential_measurable ν) hM hsupp
    (logmoment_measureLogPotential_local_integrable ν hLogν (T + R))).1
  rw [logmoment_measure_smoothed_test_potential μ hLogμ hR φ hφ hM,
    logmoment_measure_smoothed_test_potential ν hLogν hR φ hφ hM,
    ← mul_sub, ← integral_sub hPμ hPν]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have he := diskAverage_sub R (measureLogPotential μ) (measureLogPotential ν) z
    (logmoment_measureLogPotential_shift_integrable μ hLogμ z hR)
    (logmoment_measureLogPotential_shift_integrable ν hLogν z hR)
  dsimp only
  rw [he]
  ring

end EllipticLaw.Section4
