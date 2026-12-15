module

public import EllipticLaw.Section4.ZeroHeightDysonStability
public import EllipticLaw.Appendix.PlanarLogKernel

/-! # Uniform planar activity-floor costs, with the constant in (4.34) -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def activityFloorKernel (t : ℝ) (a z : ℂ) : ℝ := max 0 (Real.log (t / ‖z - a‖ ^ 2))

theorem activityFloorKernel_nonneg (t : ℝ) (a z : ℂ) : 0 ≤ activityFloorKernel t a z := le_max_left _ _

theorem activityFloorKernel_measurable (t : ℝ) (a : ℂ) : Measurable (activityFloorKernel t a) := by
  unfold activityFloorKernel
  fun_prop

theorem activityFloorKernel_eq_logCutoffGap {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (a z : ℂ) :
    activityFloorKernel t a z = 2 * logCutoffGap (Real.sqrt t) (z - a) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs1 : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
  by_cases hz : z - a = 0
  · simp only [activityFloorKernel, hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      div_zero, Real.log_zero, max_self, logCutoffGap, sub_zero]
    rw [max_eq_left (Real.log_nonpos hs.le hs1), mul_zero]
  · have hn := norm_pos_iff.mpr hz
    unfold activityFloorKernel logCutoffGap
    rw [Real.log_div ht.ne' (pow_ne_zero _ hn.ne'), Real.log_pow, Real.log_sqrt ht.le]
    norm_num only [Nat.cast_ofNat]
    have he : Real.log t - 2 * Real.log ‖z - a‖ = 2 * (Real.log t / 2 - Real.log ‖z - a‖) := by ring
    rw [he, mul_max_of_nonneg 0 _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]

theorem activityFloorKernel_integrable_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (a : ℂ) :
    Integrable (activityFloorKernel t a) (volume : Measure ℂ) ∧
      (∫ z : ℂ, activityFloorKernel t a z) ≤ Real.pi * t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs1 : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
  have hh := (planar_sub_smallBall a).logCutoffGap_integrable_bound
    (measurable_id.sub measurable_const) Real.pi_pos.le (by norm_num : (0 : ℝ) < 2) hs hs1
  have he : activityFloorKernel t a = fun z => 2 * logCutoffGap (Real.sqrt t) (z - a) :=
    funext (activityFloorKernel_eq_logCutoffGap ht ht1 a)
  rw [he]
  refine ⟨hh.1.const_mul 2, ?_⟩
  rw [integral_const_mul]
  have hb := mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Real.rpow_two, Real.sq_sqrt ht.le] at hb
  linarith

theorem activityFloorKernel_local_integral_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (a : ℂ) (E : Set ℂ) :
    IntegrableOn (activityFloorKernel t a) E ∧ (∫ z in E, activityFloorKernel t a z) ≤ Real.pi * t := by
  have hh := activityFloorKernel_integrable_bound ht ht1 a
  refine ⟨hh.1.integrableOn, ?_⟩
  exact (integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall (fun z => activityFloorKernel_nonneg t a z)) hh.1).trans hh.2

end EllipticLaw.Section4
