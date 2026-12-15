module

public import EllipticLaw.Section4.DiskPressureComparison
public import EllipticLaw.Appendix.DiskProbabilityMeasure

/-! # A fixed inner cost controls disk-average excess of a potential with small tails -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def pressureInnerCost (K T : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) T, max 0 (K + ‖z‖ ^ 2 - Real.log ‖z‖)

theorem pressureInnerCost_nonneg (K T : ℝ) : 0 ≤ pressureInnerCost K T := integral_nonneg (fun z => le_max_left _ _)

theorem pressure_inner_majorant_integrable (K T : ℝ) :
    IntegrableOn (fun z : ℂ => max 0 (K + ‖z‖ ^ 2 - Real.log ‖z‖)) (Metric.ball (0 : ℂ) T) := by
  let E := Metric.ball (0 : ℂ) T
  have hSq : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) E :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) T) (by fun_prop)).mono_set Metric.ball_subset_closedBall
  have hLog : IntegrableOn (fun z : ℂ => Real.log ‖z‖) E := by
    simpa only [sub_zero] using! log_norm_sub_integrableOn_ball 0 T
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  have hi : IntegrableOn (fun z : ℂ => K + ‖z‖ ^ 2 - Real.log ‖z‖) E :=
    ((integrable_const K).add hSq).sub hLog
  apply hi.abs.mono_nonneg (by fun_prop : Measurable (fun z : ℂ => max 0 (K + ‖z‖ ^ 2 - Real.log ‖z‖))).aestronglyMeasurable
    (ae_of_all _ (fun _ => le_max_left _ _))
  exact ae_of_all _ (fun z => max_le (abs_nonneg _) (le_abs_self _))

theorem disk_average_tail_excess_bound (f : ℂ → ℝ) {K T ε R : ℝ}
    (hε : 0 ≤ ε) (hR : 0 < R) (hi : IntegrableOn f (Metric.ball (0 : ℂ) R))
    (hUpper : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ K + ‖z‖ ^ 2)
    (hTail : ∀ᵐ z ∂(volume : Measure ℂ), T ≤ ‖z‖ → f z ≤ Real.log ‖z‖ + ε) :
    diskAverage R f 0 - diskLogBaseline R ≤ ε + pressureInnerCost K T / (Real.pi * R ^ 2) := by
  let E := Metric.ball (0 : ℂ) R
  let A := Metric.ball (0 : ℂ) T
  let g := fun z : ℂ => max 0 (K + ‖z‖ ^ 2 - Real.log ‖z‖)
  have hg : Integrable (A.indicator g) (volume : Measure ℂ) :=
    (integrable_indicator_iff measurableSet_ball).mpr (pressure_inner_majorant_integrable K T)
  have hgE := hg.mono_measure (Measure.restrict_le_self (s := E))
  have hLog : IntegrableOn (fun z : ℂ => Real.log ‖z‖) E := by
    simpa only [sub_zero] using! log_norm_sub_integrableOn_ball 0 R
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hMajor : Integrable (fun z => ε + A.indicator g z) ((volume : Measure ℂ).restrict E) :=
    (integrable_const ε).add hgE
  have hBound : ∀ᵐ z ∂((volume : Measure ℂ).restrict E), f z - Real.log ‖z‖ ≤ ε + A.indicator g z := by
    filter_upwards [ae_restrict_of_ae hUpper, ae_restrict_of_ae hTail] with z hz ht
    by_cases ha : z ∈ A
    · rw [Set.indicator_of_mem ha]
      have hh : K + ‖z‖ ^ 2 - Real.log ‖z‖ ≤ g z := le_max_right _ _
      linarith
    · rw [Set.indicator_of_notMem ha]
      have hn : T ≤ ‖z‖ := by simpa only [A, Metric.mem_ball, dist_zero_right, not_lt] using! ha
      linarith [ht hn]
  have hh := integral_mono_ae (hi.sub hLog) hMajor hBound
  change (∫ z in E, (f z - Real.log ‖z‖)) ≤ ∫ z in E, (ε + A.indicator g z) at hh
  rw [integral_sub hi hLog, integral_add (integrable_const ε) hgE, integral_const, smul_eq_mul] at hh
  have hgBound := integral_mono_measure (Measure.restrict_le_self (s := E))
    (ae_of_all _ (fun z => Set.indicator_nonneg (fun z hz => le_max_left 0 (K + ‖z‖ ^ 2 - Real.log ‖z‖)) z)) hg
  have hGlobal : (∫ z : ℂ, A.indicator g z) = pressureInnerCost K T := by
    rw [integral_indicator measurableSet_ball]
    rfl
  rw [hGlobal] at hgBound
  have hMass : ((volume : Measure ℂ).restrict E).real Set.univ = Real.pi * R ^ 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, complex_volume_ball_eq_ofReal hR.le,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hMass] at hh
  have hNum : (∫ z in E, f z) - (∫ z in E, Real.log ‖z‖) ≤
      (Real.pi * R ^ 2) * ε + pressureInnerCost K T := by
    change (∫ z in E, A.indicator g z) ≤ pressureInnerCost K T at hgBound
    linarith
  rw [← diskAverage_log_norm_eq_baseline hR]
  simp only [diskAverage, zero_add, ← sub_div]
  exact (div_le_div_of_nonneg_right hNum (by positivity : 0 ≤ Real.pi * R ^ 2)).trans_eq
    (by field_simp <;> ring)

end EllipticLaw.Section4
