module

public import EllipticLaw.Section4.RadialPressureKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The radial logarithmic pressure and its exact right derivative -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def radialLogPressure (ν : Measure ℂ) (t : ℝ) : ℝ :=
  ∫ w, radialPressureKernel t (‖w‖ ^ 2) ∂ν

theorem radialPressureKernel_integrable (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (t : ℝ) :
    Integrable (fun w : ℂ => radialPressureKernel t (‖w‖ ^ 2)) ν := by
  apply ((integrable_const |t|).add hLog).mono'
    (by unfold radialPressureKernel; fun_prop : Measurable (fun w : ℂ => radialPressureKernel t (‖w‖ ^ 2))).aestronglyMeasurable
  exact ae_of_all ν (fun w => by
    simpa only [Real.norm_eq_abs] using! radialPressureKernel_abs_bound t (sq_nonneg ‖w‖))

theorem radialLogPressure_hasRightDeriv (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (t : ℝ) :
    HasDerivWithinAt (radialLogPressure ν) (ν.real {w : ℂ | ‖w‖ ^ 2 ≤ Real.exp t}) (Set.Ici t) t := by
  let F : ℝ → ℂ → ℝ := fun s w => slope (fun r => radialPressureKernel r (‖w‖ ^ 2)) t s
  have hMeas (s : ℝ) : AEStronglyMeasurable (F s) ν := by
    dsimp only [F]
    simp only [slope_def_field]
    exact (by unfold radialPressureKernel; fun_prop : Measurable (fun w : ℂ =>
      (radialPressureKernel s (‖w‖ ^ 2) - radialPressureKernel t (‖w‖ ^ 2)) / (s - t))).aestronglyMeasurable
  have hBound : ∀ᶠ s in nhdsWithin t (Set.Ioi t), ∀ᵐ w ∂ν, ‖F s w‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all ν (fun w => radialPressureKernel_slope_norm_le t s hs.ne' (sq_nonneg ‖w‖))
  have hPoint (w : ℂ) : Tendsto (fun s => F s w) (nhdsWithin t (Set.Ioi t))
      (nhds (if ‖w‖ ^ 2 ≤ Real.exp t then (1 : ℝ) else 0)) := by
    have hh := (radialPressureKernel_hasRightDeriv t (sq_nonneg ‖w‖)).mono Set.Ioi_subset_Ici_self
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Ioi t)).mp hh
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (Eventually.of_forall hMeas) hBound (integrable_const 1) (ae_of_all ν hPoint)
  have hSlope (s : ℝ) : (∫ w, F s w ∂ν) = slope (radialLogPressure ν) t s := by
    simp only [F, slope_def_field, radialLogPressure]
    rw [integral_div, integral_sub (radialPressureKernel_integrable ν hLog s)
      (radialPressureKernel_integrable ν hLog t)]
  have hMass : (∫ w : ℂ, if ‖w‖ ^ 2 ≤ Real.exp t then (1 : ℝ) else 0 ∂ν) =
      ν.real {w : ℂ | ‖w‖ ^ 2 ≤ Real.exp t} := by
    have hSet : MeasurableSet {w : ℂ | ‖w‖ ^ 2 ≤ Real.exp t} :=
      measurableSet_le (by fun_prop) measurable_const
    change (∫ w : ℂ, ({w : ℂ | ‖w‖ ^ 2 ≤ Real.exp t}.indicator (fun _ => (1 : ℝ))) w ∂ν) = _
    rw [integral_indicator hSet, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    rfl
  have hSets : Set.Ici t \ {t} = Set.Ioi t := by
    ext s
    simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun hs => lt_of_le_of_ne hs.1 (Ne.symm hs.2), fun hs => ⟨hs.le, hs.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hSets]
  simpa only [hMass] using! hDCT.congr' (Eventually.of_forall hSlope)

theorem radialLogPressure_rightDeriv_eq (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (t : ℝ) :
    derivWithin (radialLogPressure ν) (Set.Ici t) t = ν.real {w : ℂ | ‖w‖ ^ 2 ≤ Real.exp t} :=
  (radialLogPressure_hasRightDeriv ν hLog t).derivWithin (uniqueDiffWithinAt_Ici t)

theorem squared_radius_distribution_eq_rightDeriv (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {q : ℝ} (hq : 0 < q) :
    ν.real {w : ℂ | ‖w‖ ^ 2 ≤ q} =
      derivWithin (radialLogPressure ν) (Set.Ici (Real.log q)) (Real.log q) := by
  simpa only [Real.exp_log hq] using! (radialLogPressure_rightDeriv_eq ν hLog (Real.log q)).symm

end EllipticLaw.Section4
