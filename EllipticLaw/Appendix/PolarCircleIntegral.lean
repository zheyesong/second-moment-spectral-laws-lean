module

public import EllipticLaw.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-! # Planar integrals as radial integrals of circle averages -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem measurable_complex_polar_inverse : Measurable Complex.polarCoord.symm := by
  have he : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      (fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by
    funext p
    exact Complex.polarCoord_symm_apply p
  change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
  rw [he]
  fun_prop

theorem complex_polar_inverse_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem polar_pullback_integrable (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p)) polarCoord.target := by
  have hG : Measurable (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p)) :=
    measurable_fst.mul (hm.comp measurable_complex_polar_inverse)
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he : (∫⁻ p in polarCoord.target,
      ‖p.1 * f (Complex.polarCoord.symm p)‖ₑ) = ∫⁻ z : ℂ, ‖f z‖ₑ := by
    calc
      _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ‖f (Complex.polarCoord.symm p)‖ₑ := by
        apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
        intro p hp
        dsimp only
        rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_pos hp.1]
      _ = _ := Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)
  rw [he]
  exact (hasFiniteIntegral_iff_enorm).mp hi.hasFiniteIntegral

theorem integral_circleMap_angle (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ)) =
      (2 * Real.pi) * Real.circleAverage f 0 r := by
  have hp : Function.Periodic (fun θ => f (circleMap 0 r θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [periodic_circleMap]
  have hh := hp.intervalIntegral_add_eq (-Real.pi) 0
  norm_num only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hh
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [hh, Real.circleAverage]
  simp only [smul_eq_mul]
  field_simp

theorem integral_eq_radial_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f volume) :
    (∫ z : ℂ, f z) = ∫ r in Set.Ioi (0 : ℝ), r * (2 * Real.pi) * Real.circleAverage f 0 r := by
  have hp := polar_pullback_integrable f hm hi
  have hp' : Integrable (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod, polarCoord_target] using! hp
  calc
    _ = ∫ p in polarCoord.target, p.1 * f (Complex.polarCoord.symm p) := by
      simpa only [smul_eq_mul] using! (Complex.integral_comp_polarCoord_symm f).symm
    _ = ∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r * f (circleMap 0 r θ) := by
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hp']
      simp_rw [complex_polar_inverse_eq_circleMap]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [integral_const_mul, integral_circleMap_angle]
      ring

end EllipticLaw
