module

public import EllipticLaw.Section4.RadialLogPressure

/-! # The squared-radius distribution and the atom at zero -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def squaredRadiusDistribution (ν : Measure ℂ) (q : ℝ) : ℝ := ν.real {w : ℂ | ‖w‖ ^ 2 ≤ q}

theorem squaredRadiusDistribution_eq_integral (ν : Measure ℂ) [IsFiniteMeasure ν] (q : ℝ) :
    squaredRadiusDistribution ν q = ∫ w : ℂ, if ‖w‖ ^ 2 ≤ q then (1 : ℝ) else 0 ∂ν := by
  have hSet : MeasurableSet {w : ℂ | ‖w‖ ^ 2 ≤ q} := measurableSet_le (by fun_prop) measurable_const
  symm
  change (∫ w : ℂ, ({w : ℂ | ‖w‖ ^ 2 ≤ q}.indicator (fun _ => (1 : ℝ))) w ∂ν) = _
  rw [integral_indicator hSet, integral_const, smul_eq_mul, mul_one]
  simp only [squaredRadiusDistribution, Measure.real, Measure.restrict_apply_univ]

theorem squaredRadiusDistribution_monotone (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Monotone (squaredRadiusDistribution ν) := by
  intro q r hqr
  exact measureReal_mono (fun w hw => hw.trans hqr)

theorem squaredRadiusDistribution_zero (ν : Measure ℂ) : squaredRadiusDistribution ν 0 = ν.real {0} := by
  have hSet : {w : ℂ | ‖w‖ ^ 2 ≤ 0} = {0} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hh : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      exact norm_eq_zero.mp hh
    · intro hw
      subst w
      norm_num
  exact congrArg (fun s => ν.real s) hSet

theorem squaredRadiusDistribution_tendsto_zero_right (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Tendsto (squaredRadiusDistribution ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν.real {0})) := by
  let F : ℝ → ℂ → ℝ := fun q w => if ‖w‖ ^ 2 ≤ q then 1 else 0
  have hm (q : ℝ) : AEStronglyMeasurable (F q) ν := by
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have hb (q : ℝ) : ∀ᵐ w ∂ν, ‖F q w‖ ≤ (1 : ℝ) := ae_of_all ν (fun w => by dsimp [F]; split_ifs <;> norm_num)
  have hp (w : ℂ) : Tendsto (fun q => F q w) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if w = 0 then (1 : ℝ) else 0)) := by
    by_cases hw : w = 0
    · subst w
      simp only [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [F, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), if_pos hq.le, ite_true]
    · rw [if_neg hw]
      have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds hsq).filter_mono nhdsWithin_le_nhds] with q hq
      simp only [F, if_neg (not_le.mpr hq)]
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const 1) (ae_of_all ν hp)
  have hMass : (∫ w : ℂ, if w = 0 then (1 : ℝ) else 0 ∂ν) = ν.real {0} := by
    change (∫ w : ℂ, ({0} : Set ℂ).indicator (fun _ => (1 : ℝ)) w ∂ν) = _
    rw [integral_indicator (measurableSet_singleton 0), integral_const, smul_eq_mul, mul_one]
    simp only [Measure.real, Measure.restrict_apply_univ]
  simpa only [F, ← squaredRadiusDistribution_eq_integral, hMass] using! hh

theorem squaredRadiusDistribution_tendsto_atTop (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Tendsto (squaredRadiusDistribution ν) atTop (nhds (ν.real Set.univ)) := by
  let F : ℝ → ℂ → ℝ := fun q w => if ‖w‖ ^ 2 ≤ q then 1 else 0
  have hm (q : ℝ) : AEStronglyMeasurable (F q) ν :=
    (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const).aestronglyMeasurable
  have hb (q : ℝ) : ∀ᵐ w ∂ν, ‖F q w‖ ≤ (1 : ℝ) := ae_of_all ν (fun w => by dsimp [F]; split_ifs <;> norm_num)
  have hp (w : ℂ) : Tendsto (fun q => F q w) atTop (nhds (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (‖w‖ ^ 2)] with q hq
    simp only [F, if_pos hq]
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const 1) (ae_of_all ν hp)
  simpa only [F, ← squaredRadiusDistribution_eq_integral, integral_const, smul_eq_mul, mul_one] using! hh

theorem radial_rightDeriv_tendsto_atom_zero (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    Tendsto (fun q : ℝ => derivWithin (radialLogPressure ν) (Set.Ici (Real.log q)) (Real.log q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν.real {0})) := by
  apply (squaredRadiusDistribution_tendsto_zero_right ν).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact squared_radius_distribution_eq_rightDeriv ν hLog hq

end EllipticLaw.Section4
