module

public import EllipticLaw.Appendix.DiskProbabilityMeasure

/-! # Translation of a local integral stays inside an enlarged disk -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem local_translate_integral_bound (f : ℂ → ℝ) (T R : ℝ)
    (hf : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) (v : ℂ) (hv : ‖v‖ ≤ R) :
    IntegrableOn (fun z => f (z + v)) (Metric.closedBall (0 : ℂ) T) ∧
      (∫ z in Metric.closedBall (0 : ℂ) T, |f (z + v)|) ≤
        ∫ z in Metric.closedBall (0 : ℂ) (T + R), |f z| := by
  let G := (Metric.closedBall (0 : ℂ) (T + R)).indicator f
  have hGi : Integrable G (volume : Measure ℂ) := (integrable_indicator_iff measurableSet_closedBall).mpr hf
  have hcomp := hGi.comp_add_right v
  have he (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) T) : G (z + v) = f (z + v) := by
    apply Set.indicator_of_mem
    have hzn : ‖z‖ ≤ T := by simpa only [Metric.mem_closedBall, dist_zero_right] using! hz
    have hnorm : ‖z + v‖ ≤ T + R := (norm_add_le z v).trans (add_le_add hzn hv)
    simpa only [Metric.mem_closedBall, dist_zero_right] using! hnorm
  have hEq : (fun z => G (z + v)) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) T)] (fun z => f (z + v)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact he z hz
  refine ⟨hcomp.integrableOn.congr hEq, ?_⟩
  calc
    _ = ∫ z in Metric.closedBall (0 : ℂ) T, |G (z + v)| :=
      integral_congr_ae (hEq.mono (fun _ h => congrArg abs h.symm))
    _ ≤ ∫ z : ℂ, |G (z + v)| :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => abs_nonneg _)) hcomp.abs
    _ = ∫ z : ℂ, |G z| := integral_add_right_eq_self (fun z : ℂ => |G z|) v
    _ = _ := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1
      funext z
      dsimp only [G]
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (T + R)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]

end EllipticLaw
