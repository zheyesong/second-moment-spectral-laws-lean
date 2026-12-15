module

public import EllipticLaw.Section4.UniformLogarithmicTails

/-! # Comparing two potentials through a bounded continuous logarithmic kernel -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem truncatedLogPotential_local_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (T : ℝ) :
    IntegrableOn (truncatedLogPotential ν δ r) (Metric.closedBall (0 : ℂ) T) := by
  let m := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  exact bounded_real_function_integrable m _ (truncatedLogPotential_measurable ν δ r) _
    (truncatedLogPotential_abs_bound ν hδ hδ1 hr)

theorem localPotentialDistance_truncation_bound (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (T : ℝ) (hTr : T ≤ r) :
    localPotentialDistance μ ν T ≤ Real.pi * δ ^ 2 +
      ((volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) T)) *
        ((∫ w, logarithmicTailKernel r w ∂μ) + ∫ w, logarithmicTailKernel r w ∂ν) +
      ∫ z in Metric.closedBall (0 : ℂ) T,
        |truncatedLogPotential μ δ r z - truncatedLogPotential ν δ r z| := by
  let m := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)
  have hμ := potential_truncation_local_error μ hLogμ hδ hδ1 hr T hTr
  have hν := potential_truncation_local_error ν hLogν hδ hδ1 hr T hTr
  have hMid := ((truncatedLogPotential_local_integrable μ hδ hδ1 hr T).sub
    (truncatedLogPotential_local_integrable ν hδ hδ1 hr T)).abs
  have hLeft := ((logmoment_measureLogPotential_local_integrable μ hLogμ T).sub
    (logmoment_measureLogPotential_local_integrable ν hLogν T)).abs
  have hMajor := (hμ.1.add hMid).add hν.1
  have hh := integral_mono hLeft hMajor (fun z => by
    change |measureLogPotential μ z - measureLogPotential ν z| ≤
      (|measureLogPotential μ z - truncatedLogPotential μ δ r z| +
        |truncatedLogPotential μ δ r z - truncatedLogPotential ν δ r z|) +
      |measureLogPotential ν z - truncatedLogPotential ν δ r z|
    have h₁ := abs_sub_le (measureLogPotential μ z) (truncatedLogPotential μ δ r z) (measureLogPotential ν z)
    have h₂ := abs_sub_le (truncatedLogPotential μ δ r z) (truncatedLogPotential ν δ r z) (measureLogPotential ν z)
    rw [abs_sub_comm (truncatedLogPotential ν δ r z) (measureLogPotential ν z)] at h₂
    linarith)
  change localPotentialDistance μ ν T ≤ ∫ z, ((|measureLogPotential μ z - truncatedLogPotential μ δ r z| +
    |truncatedLogPotential μ δ r z - truncatedLogPotential ν δ r z|) +
      |measureLogPotential ν z - truncatedLogPotential ν δ r z|) ∂m at hh
  have he₁ := integral_add (hμ.1.add hMid) hν.1
  have he₂ := integral_add hμ.1 hMid
  simp only [Pi.add_apply, Pi.sub_apply] at he₁ he₂
  dsimp only [m] at hh
  rw [he₁, he₂] at hh
  linarith [hμ.2, hν.2]

end EllipticLaw.Section4
