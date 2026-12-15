module

public import EllipticLaw.Section4.PhaseDataContinuity
public import EllipticLaw.Appendix.IntegralSquareConvergence

/-! # Local L1 continuity of the actual phase-polynomial logarithm -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem normalizedPhaseLog_local_L1_tendsto_of_data_tendsto (w : PermutationPhases ι)
    {p : ℕ → (ι → ℂ) × Matrix ι ι ℂ} {p₀ : (ι → ℂ) × Matrix ι ι ℂ}
    (hp : Tendsto p atTop (nhds p₀)) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) E) :
    Tendsto (fun n => ∫ z in E,
      |normalizedPhaseLog w (p n).1 (p n).2 z - normalizedPhaseLog w p₀.1 p₀.2 z|)
      atTop (nhds 0) := by
  have hRad : Continuous (fun q : (ι → ℂ) × Matrix ι ι ℂ => phaseRootRadius w q.1 q.2 ^ 2) :=
    (phaseRootRadius_data_continuous w).pow 2
  obtain ⟨C, hC⟩ := (hRad.continuousAt.tendsto.comp hp).bddAbove_range
  have hm (q : (ι → ℂ) × Matrix ι ι ℂ) : Measurable (normalizedPhaseLog w q.1 q.2) :=
    (normalizedPhaseLog_joint_measurable w q.1).comp (measurable_const.prodMk measurable_id)
  apply tendsto_L1_of_integral_square_bound ((volume : Measure ℂ).restrict E)
    (fun n => normalizedPhaseLog w (p n).1 (p n).2) (normalizedPhaseLog w p₀.1 p₀.2)
    (fun n => (hm (p n)).aestronglyMeasurable) (hm p₀).aestronglyMeasurable
    (2 * Real.pi + 2 * (∫ z in E, ‖z‖ ^ 2) + ((volume : Measure ℂ).restrict E).real Set.univ * (2 * C))
  · intro n
    exact (normalizedPhaseLog_local_square_bound w (p n).1 (p n).2 E hz2).1
  · intro n
    apply (normalizedPhaseLog_local_square_bound w (p n).1 (p n).2 E hz2).2.trans
    have hh := hC (Set.mem_range_self n)
    gcongr
    exact hh
  · filter_upwards [ae_restrict_of_ae (ae_phasePolynomial_ne_zero w p₀.1 p₀.2)] with z hz
    have hEval := (phasePolynomial_eval_data_continuous w z).continuousAt.tendsto.comp hp
    have hLog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).tendsto.comp hEval.norm
    exact hLog.div_const (Fintype.card ι : ℝ)

end EllipticLaw.Section4
