module

public import EllipticLaw.Section4.PotentialTruncationError

/-! # Weak convergence gives local L1 convergence of doubly truncated potentials -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def truncatedLogKernelTest {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r)
    (z : ℂ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun w => truncatedLogKernel δ r (z - w))
    ((truncatedLogKernel_continuous hδ r).comp (continuous_const.sub continuous_id))
    (|Real.log δ| + |Real.log (2 * r)|) (fun w => by
      rw [Real.norm_eq_abs]
      exact truncatedLogKernel_abs_bound hδ hδ1 hr _)

theorem truncatedLogPotential_abs_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (z : ℂ) :
    |truncatedLogPotential ν δ r z| ≤ |Real.log δ| + |Real.log (2 * r)| := by
  have hn := norm_integral_le_integral_norm (fun w => truncatedLogKernel δ r (z - w)) (μ := ν)
  have hh := integral_mono (truncatedLogKernel_integrable ν hδ hδ1 hr z).norm (integrable_const _)
    (fun w => by
      rw [Real.norm_eq_abs]
      exact truncatedLogKernel_abs_bound hδ hδ1 hr _)
  rw [integral_const, probReal_univ, one_smul] at hh
  exact hn.trans hh

theorem weak_truncatedLogPotential_tendsto (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (z : ℂ) :
    Tendsto (fun n => truncatedLogPotential (μ n) δ r z) atTop (nhds (truncatedLogPotential ν δ r z)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) (truncatedLogKernelTest hδ hδ1 hr z)

theorem weak_truncatedLogPotential_local_L1_tendsto (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (T : ℝ) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) T,
      |truncatedLogPotential (μ n) δ r z - truncatedLogPotential ν δ r z|) atTop (nhds 0) := by
  let m := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let C := |Real.log δ| + |Real.log (2 * r)|
  have hPoint (z : ℂ) : Tendsto (fun n => |truncatedLogPotential (μ n) δ r z - truncatedLogPotential ν δ r z|)
      atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using!
      ((weak_truncatedLogPotential_tendsto μ ν hWeak hδ hδ1 hr z).sub_const (truncatedLogPotential ν δ r z)).abs
  have hh := tendsto_integral_of_dominated_convergence (μ := m) (fun _ => 2 * C)
    (fun n => ((truncatedLogPotential_measurable (μ n) δ r).sub
      (truncatedLogPotential_measurable ν δ r)).abs.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all m (fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by
        have h₁ := truncatedLogPotential_abs_bound (μ n : Measure ℂ) hδ hδ1 hr z
        have h₂ := truncatedLogPotential_abs_bound (ν : Measure ℂ) hδ hδ1 hr z
        dsimp only [C]
        linarith))) (ae_of_all m hPoint)
  simpa only [integral_zero] using! hh

end EllipticLaw.Section4
