module

public import EllipticLaw.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The elementary radial integral in the disk logarithmic potential -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def radialLogPrimitive (r : ℝ) : ℝ := r ^ 2 / 2 * Real.log r - r ^ 2 / 4

theorem continuous_radialLogPrimitive : Continuous radialLogPrimitive := by
  have hh : Continuous (fun r : ℝ => r * (r * Real.log r) / 2 - r ^ 2 / 4) :=
    ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub ((continuous_id.pow 2).div_const 4)
  convert hh using 1
  funext r
  unfold radialLogPrimitive
  ring

theorem hasDerivAt_radialLogPrimitive {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt radialLogPrimitive (r * Real.log r) r := by
  have hh := ((((hasDerivAt_id r).pow 2).div_const 2).mul (Real.hasDerivAt_log hr)).sub
    (((hasDerivAt_id r).pow 2).div_const 4)
  convert hh using 1
  · rfl
  · dsimp only [id_eq, Pi.pow_apply]
    field_simp
    ring

theorem integral_mul_log_from_zero {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, r * Real.log r) = R ^ 2 / 2 * Real.log R - R ^ 2 / 4 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    continuous_radialLogPrimitive.continuousOn
    (fun r hr => hasDerivAt_radialLogPrimitive hr.1.ne')
    (Real.continuous_mul_log.intervalIntegrable (μ := (volume : Measure ℝ)) 0 R)
  simpa only [radialLogPrimitive, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul,
    sub_zero] using! hh

theorem intervalIntegrable_mul_log_max (a R : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R) :
    IntervalIntegrable (fun r : ℝ => r * Real.log (max r a)) volume 0 R := by
  by_cases ha0 : a = 0
  · subst a
    have hc : ContinuousOn (fun r : ℝ => r * Real.log (max r 0)) (Set.Icc 0 R) := by
      apply Real.continuous_mul_log.continuousOn.congr
      intro r hr
      dsimp only
      rw [max_eq_left hr.1]
    exact hc.intervalIntegrable_of_Icc hR
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hh : Continuous (fun r : ℝ => r * Real.log (max r a)) := by
      apply continuous_id.mul
      apply Continuous.log (continuous_id.max continuous_const)
      intro r
      exact (hap.trans_le (le_max_right r a)).ne'
    exact hh.intervalIntegrable 0 R

theorem integral_mul_log_max_of_le {a R : ℝ} (hR : 0 ≤ R) (hRa : R ≤ a) :
    (∫ r in (0 : ℝ)..R, r * Real.log (max r a)) = R ^ 2 / 2 * Real.log a := by
  calc
    _ = ∫ r in (0 : ℝ)..R, r * Real.log a := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hR] at hr
      dsimp only
      rw [max_eq_right (hr.2.trans hRa)]
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

theorem integral_mul_log_max_of_ge {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) :
    (∫ r in (0 : ℝ)..R, r * Real.log (max r a)) =
      R ^ 2 / 2 * Real.log R - R ^ 2 / 4 + a ^ 2 / 4 := by
  have hR := ha.trans haR
  have he : (∫ r in a..R, r * Real.log (max r a)) = ∫ r in a..R, r * Real.log r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le haR] at hr
    dsimp only
    rw [max_eq_left hr.1]
  have hmax : IntervalIntegrable (fun r : ℝ => r * Real.log (max r a)) volume a R := by
    apply (Real.continuous_mul_log.intervalIntegrable (μ := (volume : Measure ℝ)) a R).congr_uIoo
    intro r hr
    rw [Set.uIoo_of_le haR] at hr
    dsimp only
    rw [max_eq_left hr.1.le]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_log_max a a ha ha) hmax
  rw [integral_mul_log_max_of_le ha le_rfl, he] at hsplit
  have hlog := intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_mul_log.intervalIntegrable (μ := (volume : Measure ℝ)) 0 a) (Real.continuous_mul_log.intervalIntegrable (μ := (volume : Measure ℝ)) a R)
  rw [integral_mul_log_from_zero ha, integral_mul_log_from_zero hR] at hlog
  linarith

theorem integral_radial_disk_smoothing {R : ℝ} (hR : 0 < R) :
    (∫ r in (0 : ℝ)..R, r * (Real.log R - 1 / 2 + r ^ 2 / (2 * R ^ 2) - Real.log r)) = R ^ 2 / 8 := by
  have he : (fun r : ℝ => r * (Real.log R - 1 / 2 + r ^ 2 / (2 * R ^ 2) - Real.log r)) =
      (fun r => r * (Real.log R - 1 / 2) + r ^ 3 / (2 * R ^ 2) - r * Real.log r) := by
    funext r
    ring
  have hlin : IntervalIntegrable (fun r : ℝ => r * (Real.log R - 1 / 2)) volume 0 R := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hpoly : IntervalIntegrable (fun r : ℝ => r ^ 3 / (2 * R ^ 2)) volume 0 R := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hlog : IntervalIntegrable (fun r : ℝ => r * Real.log r) volume 0 R :=
    Real.continuous_mul_log.intervalIntegrable 0 R
  have hsub := intervalIntegral.integral_sub (hlin.add hpoly) hlog
  rw [he, hsub, intervalIntegral.integral_add hlin hpoly,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id,
    integral_pow, integral_mul_log_from_zero hR.le]
  norm_num
  field_simp
  ring

end EllipticLaw
