module

public import EllipticLaw.Appendix.PolarCircleIntegral

/-! # Disk integrals obtained from circle averages -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem circleAverage_indicator_ball_zero (f : ℂ → ℝ) (R r : ℝ) :
    Real.circleAverage ((Metric.ball (0 : ℂ) R).indicator f) 0 r =
      if |r| < R then Real.circleAverage f 0 r else 0 := by
  by_cases hr : |r| < R
  · rw [ite_eq_left hr]
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖ = |r| := by simpa only [Metric.mem_sphere, dist_zero_right] using! hz
    apply Set.indicator_of_mem
    simpa only [Metric.mem_ball, dist_zero_right, hn] using! hr
  · rw [ite_eq_right hr]
    calc
      _ = Real.circleAverage (fun _ : ℂ => (0 : ℝ)) 0 r := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖ = |r| := by simpa only [Metric.mem_sphere, dist_zero_right] using! hz
        apply Set.indicator_of_notMem
        simpa only [Metric.mem_ball, dist_zero_right, hn] using! hr
      _ = 0 := Real.circleAverage_const _ _ _

theorem integral_ball_eq_radial_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (R : ℝ)
    (hi : IntegrableOn f (Metric.ball (0 : ℂ) R)) :
    (∫ z in Metric.ball (0 : ℂ) R, f z) =
      ∫ r in Set.Ioo (0 : ℝ) R, r * (2 * Real.pi) * Real.circleAverage f 0 r := by
  have hgi : Integrable ((Metric.ball (0 : ℂ) R).indicator f) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hi
  have hh := integral_eq_radial_circleAverage ((Metric.ball (0 : ℂ) R).indicator f)
    (hm.indicator measurableSet_ball) hgi
  rw [integral_indicator measurableSet_ball] at hh
  calc
    _ = ∫ r in Set.Ioi (0 : ℝ), r * (2 * Real.pi) *
        Real.circleAverage ((Metric.ball (0 : ℂ) R).indicator f) 0 r := hh
    _ = ∫ r in Set.Ioi (0 : ℝ), (Set.Iio R).indicator
        (fun r => r * (2 * Real.pi) * Real.circleAverage f 0 r) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [circleAverage_indicator_ball_zero, abs_of_pos hr]
      by_cases hrr : r < R <;> simp [hrr]
    _ = _ := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      change (∫ r in Set.Iio R ∩ Set.Ioi (0 : ℝ), r * (2 * Real.pi) * Real.circleAverage f 0 r) = _
      have he : Set.Iio R ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 R := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
        exact and_comm
      rw [he]

end EllipticLaw
