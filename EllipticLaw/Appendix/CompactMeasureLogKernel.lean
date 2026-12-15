module

public import EllipticLaw.Appendix.DiskKernelNormalization
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # Local Fubini integrability of logarithmic potentials of compactly supported laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def measureLogPotential (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, Real.log ‖z - w‖ ∂μ

theorem measureLogPotential_measurable (μ : Measure ℂ) [SFinite μ] : Measurable (measureLogPotential μ) := by
  exact (by fun_prop : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)).stronglyMeasurable.integral_prod_right'.measurable

theorem compact_measure_log_kernel_prod_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ w ∂μ, ‖w‖ ≤ M) (z : ℂ) (R : ℝ) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖z + p.2 - p.1‖)
      (μ.prod (volume.restrict (Metric.ball (0 : ℂ) R))) := by
  let ν : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) R)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    have hh : (volume : Measure ℂ) (Metric.ball (0 : ℂ) R) < ∞ := measure_ball_lt_top
    exact hh.ne)
  let C := ‖z‖ + |R| + M
  have hm : Measurable (fun p : ℂ × ℂ => |Real.log ‖z + p.2 - p.1‖|) := by fun_prop
  have hfib : ∀ᵐ w ∂μ,
      Integrable (fun v : ℂ => |Real.log ‖z + v - w‖|) ν ∧
      (∫ v, |Real.log ‖z + v - w‖| ∂ν) ≤ ν.real Set.univ * C + Real.pi / 2 := by
    filter_upwards [hM] with w hw
    have he (v : ℂ) : z + v - w = v - (w - z) := by ring
    have hg := planar_negative_log_restrict_bound (w - z) (Metric.ball (0 : ℂ) R)
    have hmajor : Integrable (fun v : ℂ => C + logCutoffGap 1 (v - (w - z))) ν :=
      (integrable_const _).add hg.1
    have hb : ∀ᵐ v ∂ν, |Real.log ‖z + v - w‖| ≤ C + logCutoffGap 1 (v - (w - z)) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
      have hvn : ‖v‖ ≤ |R| := by
        have hh : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using! hv
        exact hh.le.trans (le_abs_self _)
      have hnorm : ‖z + v - w‖ ≤ C := by
        calc
          _ ≤ ‖z + v‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ (‖z‖ + ‖v‖) + ‖w‖ := add_le_add (norm_add_le z v) le_rfl
          _ ≤ C := by change (‖z‖ + ‖v‖) + ‖w‖ ≤ ‖z‖ + |R| + M; linarith
      rw [he]
      have hnorm' : ‖v - (w - z)‖ ≤ C := by rw [← he]; exact hnorm
      exact (abs_log_norm_le_norm_add_gap (v - (w - z))).trans (add_le_add hnorm' le_rfl)
    have hmi : Measurable (fun v : ℂ => |Real.log ‖z + v - w‖|) := by fun_prop
    have hi := hmajor.mono_nonneg hmi.aestronglyMeasurable (ae_of_all _ (fun _ => abs_nonneg _)) hb
    refine ⟨hi, ?_⟩
    have hh := integral_mono_ae hi hmajor hb
    rw [integral_add (integrable_const _) hg.1, integral_const, smul_eq_mul] at hh
    exact hh.trans (add_le_add le_rfl hg.2)
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound μ ν hm (fun _ => abs_nonneg _)
    (fun _ => ν.real Set.univ * C + Real.pi / 2) (integrable_const _) hfib
  have hlog : AEStronglyMeasurable (fun p : ℂ × ℂ => Real.log ‖z + p.2 - p.1‖) (μ.prod ν) :=
    (by fun_prop : Measurable (fun p : ℂ × ℂ => Real.log ‖z + p.2 - p.1‖)).aestronglyMeasurable
  exact (integrable_norm_iff hlog).mp (by simpa only [Real.norm_eq_abs] using! hh.1)

end EllipticLaw
