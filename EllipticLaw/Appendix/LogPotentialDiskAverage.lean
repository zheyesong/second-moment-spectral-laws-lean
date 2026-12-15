module

public import EllipticLaw.Appendix.CompactMeasureLogKernel

/-! # Disk averaging a potential equals convolution with the logarithmic smoothing kernel -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def diskAverage (R : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (∫ v in Metric.ball (0 : ℂ) R, f (z + v)) / (Real.pi * R ^ 2)

theorem compact_measure_diskLogPotential_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ w ∂μ, ‖w‖ ≤ M) (z : ℂ) (R : ℝ) :
    Integrable (fun w => diskLogPotential R (w - z)) μ := by
  have hh := (compact_measure_log_kernel_prod_integrable μ hM z R).integral_prod_left.div_const
    (Real.pi * R ^ 2)
  apply hh.congr
  apply ae_of_all
  intro w
  change ((∫ v in Metric.ball (0 : ℂ) R, Real.log ‖z + v - w‖) / (Real.pi * R ^ 2)) = _
  unfold diskLogPotential
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro v
  dsimp only
  rw [show z + v - w = v - (w - z) by ring]

theorem diskAverage_measureLogPotential (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ w ∂μ, ‖w‖ ≤ M) (z : ℂ) (R : ℝ) :
    diskAverage R (measureLogPotential μ) z = ∫ w, diskLogPotential R (w - z) ∂μ := by
  have hi := compact_measure_log_kernel_prod_integrable μ hM z R
  have hfub : (∫ w, (∫ v in Metric.ball (0 : ℂ) R, Real.log ‖z + v - w‖) ∂μ) =
      ∫ v in Metric.ball (0 : ℂ) R, ∫ w, Real.log ‖z + v - w‖ ∂μ :=
    integral_integral_swap hi
  unfold diskAverage measureLogPotential
  rw [← hfub, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  change ((∫ v in Metric.ball (0 : ℂ) R, Real.log ‖z + v - w‖) / (Real.pi * R ^ 2)) = diskLogPotential R (w - z)
  unfold diskLogPotential
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro v
  dsimp only
  rw [show z + v - w = v - (w - z) by ring]

theorem compact_measure_log_smoothing_identity (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ w ∂μ, ‖w‖ ≤ M) {R : ℝ} (hR : 0 < R) (z : ℂ)
    (hlog : Integrable (fun w => Real.log ‖z - w‖) μ) :
    (∫ w, normalizedDiskLogKernel R (w - z) ∂μ) =
      (4 / (Real.pi * R ^ 2)) * (diskAverage R (measureLogPotential μ) z - measureLogPotential μ z) := by
  have hd := compact_measure_diskLogPotential_integrable μ hM z R
  have hlog' : Integrable (fun w => Real.log ‖w - z‖) μ := by
    convert hlog using 1
    funext w
    rw [norm_sub_rev]
  change (∫ w, (4 / (Real.pi * R ^ 2)) * diskLogSmoothingKernel R (w - z) ∂μ) = _
  rw [integral_const_mul]
  simp_rw [← diskLogPotential_sub_log_eq_kernel hR]
  rw [integral_sub hd hlog', ← diskAverage_measureLogPotential μ hM z R]
  congr 1
  congr 1
  unfold measureLogPotential
  apply integral_congr_ae
  apply ae_of_all
  intro w
  change Real.log ‖w - z‖ = Real.log ‖z - w‖
  rw [norm_sub_rev]

end EllipticLaw
