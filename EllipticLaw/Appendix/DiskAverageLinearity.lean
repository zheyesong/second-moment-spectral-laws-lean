module

public import EllipticLaw.Appendix.DiskAverageLocalL1

/-! # Linearity and local integrability for disk averages of compact-law potentials -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_sub (R : ℝ) (f g : ℂ → ℝ) (z : ℂ)
    (hf : IntegrableOn (fun v => f (z + v)) (Metric.ball (0 : ℂ) R))
    (hg : IntegrableOn (fun v => g (z + v)) (Metric.ball (0 : ℂ) R)) :
    diskAverage R (f - g) z = diskAverage R f z - diskAverage R g z := by
  unfold diskAverage
  simp only [Pi.sub_apply]
  rw [integral_sub hf hg, sub_div]

theorem compact_measureLogPotential_shift_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ w ∂μ, ‖w‖ ≤ M) (z : ℂ) (R : ℝ) :
    IntegrableOn (fun v => measureLogPotential μ (z + v)) (Metric.ball (0 : ℂ) R) := by
  have hh := (compact_measure_log_kernel_prod_integrable μ hM z R).integral_prod_right
  simpa only [measureLogPotential] using! hh

theorem compact_measureLogPotential_local_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ w ∂μ, ‖w‖ ≤ M) (T : ℝ) :
    IntegrableOn (measureLogPotential μ) (Metric.closedBall (0 : ℂ) T) := by
  have hh := compact_measureLogPotential_shift_integrable μ hM 0 (T + 1)
  have hi : IntegrableOn (measureLogPotential μ) (Metric.ball (0 : ℂ) (T + 1)) := by
    simpa only [zero_add] using! hh
  exact hi.mono_set (Metric.closedBall_subset_ball (by linarith))

end EllipticLaw
