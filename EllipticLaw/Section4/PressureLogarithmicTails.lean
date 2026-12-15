module

public import EllipticLaw.Section4.WeakLimitLogMoment

/-! # The pressure comparison implies the logarithmic-tail bound in Corollary 4.2 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem logmoment_disk_potential_pressure_difference_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {R : ℝ} (hR : 0 < R) :
    diskAverage R (measureLogPotential ν) 0 - diskAverage R (permanentPressure S a) 0 ≤
      pressurePotentialDistance S a ν R / (Real.pi * R ^ 2) := by
  let E := Metric.ball (0 : ℂ) R
  let F := Metric.closedBall (0 : ℂ) R
  have hp := permanentPressure_integrableOn_ball S a hS R
  have hpF : IntegrableOn (permanentPressure S a) F :=
    (permanentPressure_integrableOn_ball S a hS (R + 1)).mono_set (Metric.closedBall_subset_ball (by linarith))
  have huF := logmoment_measureLogPotential_local_integrable ν hLog R
  have hu : IntegrableOn (measureLogPotential ν) E := huF.mono_set Metric.ball_subset_closedBall
  have hNorm := norm_integral_le_integral_norm (μ := (volume : Measure ℂ).restrict E)
    (fun z => permanentPressure S a z - measureLogPotential ν z)
  rw [integral_sub hp hu] at hNorm
  simp only [Real.norm_eq_abs] at hNorm
  have hDiff : (∫ z in E, measureLogPotential ν z) - (∫ z in E, permanentPressure S a z) ≤
      ∫ z in E, |permanentPressure S a z - measureLogPotential ν z| := by
    have hh := neg_le_abs ((∫ z in E, permanentPressure S a z) - ∫ z in E, measureLogPotential ν z)
    linarith
  have hBig := integral_mono_measure
    (Measure.restrict_mono_set (volume : Measure ℂ) Metric.ball_subset_closedBall)
    (ae_of_all _ (fun z => abs_nonneg (permanentPressure S a z - measureLogPotential ν z))) (hpF.sub huF).abs
  simp only [diskAverage, zero_add]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (hDiff.trans hBig) (by positivity)


theorem logarithmic_tail_pressure_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 1 ≤ R) :
    (∫ w, logarithmicTailKernel R w ∂ν) ≤ diskAverage R (permanentPressure S a) 0 - diskLogBaseline R +
      pressurePotentialDistance S a ν R / (Real.pi * R ^ 2) := by
  have hh := logarithmic_tail_le_disk_excess ν hLog hR
  have hDiff := logmoment_disk_potential_pressure_difference_bound S a hS ν hLog (by linarith : 0 < R)
  linarith

theorem uniformLogarithmicTails_of_pressure_comparison (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hUpper : UniformPressureQuadraticUpper S a)
    (hTail : UniformPressureTails S a) (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    UniformLogarithmicTails ν := by
  intro η hη
  obtain ⟨R, hR₁, hN⟩ := uniform_disk_pressure_excess_small S a hUpper hTail (η / 4) (by linarith)
  have hErr : Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) R / (Real.pi * R ^ 2))
      atTop (nhds 0) := by
    simpa only [zero_div] using! (hPressure R).div_const (Real.pi * R ^ 2)
  refine ⟨R, hR₁, ?_⟩
  filter_upwards [hN, hErr.eventually (eventually_lt_nhds (show 0 < η / 4 by linarith))] with n hn hen
  have hh := logarithmic_tail_pressure_bound (S.S n) (a n) (S.nonneg n) (ν n) (hLog n) hR₁
  linarith

theorem uniformLogarithmicTails_of_row_tails_pressure (S : GeneralProfileSequence)
    (hTail : HasLogarithmicRowTails S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    UniformLogarithmicTails ν :=
  uniformLogarithmicTails_of_pressure_comparison S a
    (uniformPressureQuadraticUpper_of_row_tails S hTail a hA)
    (uniformPressureTails_of_row_tails S hTail a hA) ν hLog hPressure

theorem uniformLogarithmicTails_of_rescaled_row_tails_pressure (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hTail : HasLogarithmicRowTails (S.rescale r c))
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0))
    (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T) atTop (nhds 0)) :
    UniformLogarithmicTails ν := by
  have hQuad := uniformPressureQuadraticUpper_of_bounded_rescaling S r c hr hc a
    (uniformPressureQuadraticUpper_of_row_tails (S.rescale r c) hTail a hA) hCost.bddAbove_range
  have hT := uniformPressureTails_of_vanishing_rescaling S r c hr hc a
    (uniformPressureTails_of_row_tails (S.rescale r c) hTail a hA) hCost
  exact uniformLogarithmicTails_of_pressure_comparison S a hQuad hT ν hLog hPressure

end EllipticLaw.Section4
