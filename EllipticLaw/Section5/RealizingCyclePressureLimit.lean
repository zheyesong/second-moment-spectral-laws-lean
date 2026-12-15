module

public import EllipticLaw.Section5.RealizingCyclePressure

/-! # Cycle-pressure convergence at arbitrary relative rates of the two sizes -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cycle_pressure_error_tendsto (m L : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hL : Tendsto L atTop atTop) (t : ℝ) :
    Tendsto (fun n => (1 + 2 * Real.log 2 + |t|) / (L n + 1 : ℝ) +
      (Real.log (m n + 1 : ℝ) + |t|) / m n) atTop (nhds 0) := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hLR : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hL1 := (tendsto_atTop_add_const_right atTop (1 : ℝ) hLR).const_div_atTop
    (1 + 2 * Real.log 2 + |t|)
  have hLog : Tendsto (fun n => Real.log (m n + 1 : ℝ) / (m n : ℝ)) atTop (nhds 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) hmR)
    apply hh.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply, pow_one, one_mul]
    congr 1
    ring
  have hConst := hmR.const_div_atTop |t|
  simpa only [add_div, add_zero, zero_add] using hL1.add (hLog.add hConst)

theorem realizing_cycle_pressure_tendsto (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    (m L : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hL : Tendsto L atTop atTop) (t : ℝ) :
    Tendsto (fun n => scalarPermanentPressure (realizingCycleProfile (m := m n) ν (L n)) t)
      atTop (nhds (radialLogPressure ν t)) := by
  have hmPos : ∀ᶠ n in atTop, 0 < m n := hm.eventually (eventually_gt_atTop 0)
  have hLPos : ∀ᶠ n in atTop, 0 < L n := hL.eventually (eventually_gt_atTop 0)
  have hBoundError : ∀ᶠ n in atTop,
      |scalarPermanentPressure (realizingCycleProfile (m := m n) ν (L n)) t - radialLogPressure ν t| ≤
        (1 + 2 * Real.log 2 + |t|) / (L n + 1 : ℝ) + (Real.log (m n + 1 : ℝ) + |t|) / m n := by
    filter_upwards [hmPos, hLPos] with n hmn hLn
    letI : NeZero (m n) := ⟨Nat.ne_of_gt hmn⟩
    exact realizing_cycle_pressure_error ν hBound hRatio hLn t
  have hAbs := squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg
    (scalarPermanentPressure (realizingCycleProfile (m := m n) ν (L n)) t - radialLogPressure ν t)))
      hBoundError (cycle_pressure_error_tendsto m L hm hL t)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using hAbs

end EllipticLaw.Section5
