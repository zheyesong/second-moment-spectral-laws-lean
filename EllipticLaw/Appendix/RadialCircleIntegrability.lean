module

public import EllipticLaw.Appendix.DiskCircleIntegral

/-! # Integrability of radial circle averages inherited from disk integrability -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrableOn_radial_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (R : ℝ)
    (hi : IntegrableOn f (Metric.ball (0:ℂ) R)) :
    IntegrableOn (fun r => r*(2*Real.pi)*Real.circleAverage f 0 r) (Set.Ioo (0:ℝ) R) := by
  let g := (Metric.ball (0:ℂ) R).indicator f
  have hgm : Measurable g := hm.indicator measurableSet_ball
  have hgi : Integrable g volume := (integrable_indicator_iff measurableSet_ball).mpr hi
  have hp := polar_pullback_integrable g hgm hgi
  have hp' : Integrable (fun p : ℝ × ℝ => p.1*g (Complex.polarCoord.symm p))
      ((volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod,polarCoord_target] using! hp
  have hRad : Integrable (fun r => r*(2*Real.pi)*Real.circleAverage g 0 r)
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    have hh := hp'.integral_prod_left
    have he : (fun r => ∫ θ in Set.Ioo (-Real.pi) Real.pi, r*g (Complex.polarCoord.symm (r,θ))) =
        (fun r => r*(2*Real.pi)*Real.circleAverage g 0 r) := by
      funext r
      simp_rw [complex_polar_inverse_eq_circleMap]
      rw [integral_const_mul,integral_circleMap_angle]
      ring
    rwa [he] at hh
  have hRadOn : IntegrableOn (fun r => r*(2*Real.pi)*Real.circleAverage g 0 r) (Set.Ioi (0:ℝ)) := hRad
  have hRestrict := hRadOn.mono_set (by intro r hr; exact hr.1 : Set.Ioo (0:ℝ) R ⊆ Set.Ioi (0:ℝ))
  apply hRestrict.congr
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
  dsimp only [g]
  rw [circleAverage_indicator_ball_zero,abs_of_pos hr.1,ite_eq_left hr.2]

theorem intervalIntegrable_radial_circleAverage (f : ℂ → ℝ) (hm : Measurable f) {R : ℝ}
    (hR : 0 ≤ R) (hi : IntegrableOn f (Metric.ball (0:ℂ) R)) :
    IntervalIntegrable (fun r => r*(2*Real.pi)*Real.circleAverage f 0 r) volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mpr (integrableOn_radial_circleAverage f hm R hi)

end EllipticLaw
