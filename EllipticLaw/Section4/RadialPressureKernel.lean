module

public import EllipticLaw.Section4.PressureZeroMeasureComparison
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The log-radius kernel and its right derivative, including an atom at zero -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def radialPressureKernel (t q : ℝ) : ℝ := Real.log (max (Real.exp t) q)

theorem radialPressureKernel_eq_self {t q : ℝ} (hq : q ≤ Real.exp t) :
    radialPressureKernel t q = t := by rw [radialPressureKernel, max_eq_left hq, Real.log_exp]

theorem radialPressureKernel_eq_log {t q : ℝ} (hq : Real.exp t ≤ q) :
    radialPressureKernel t q = Real.log q := by rw [radialPressureKernel, max_eq_right hq]

theorem radialPressureKernel_eq_max {t q : ℝ} (hq : 0 < q) :
    radialPressureKernel t q = max t (Real.log q) := by
  by_cases h : q ≤ Real.exp t
  · rw [radialPressureKernel_eq_self h, max_eq_left ((Real.log_le_iff_le_exp hq).mpr h)]
  · have h' : Real.exp t < q := lt_of_not_ge h
    rw [radialPressureKernel_eq_log h'.le, max_eq_right ((Real.le_log_iff_exp_le hq).mpr h'.le)]

theorem radialPressureKernel_ge_self (t q : ℝ) : t ≤ radialPressureKernel t q := by
  have hh := Real.log_le_log (Real.exp_pos t) (le_max_left (Real.exp t) q)
  simpa only [Real.log_exp, radialPressureKernel] using! hh

theorem radialPressureKernel_abs_bound (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    |radialPressureKernel t q| ≤ |t| + Real.log (1 + q) := by
  have hLog : 0 ≤ Real.log (1 + q) := Real.log_nonneg (by linarith)
  have hLower := radialPressureKernel_ge_self t q
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le t]
  · by_cases h : q ≤ Real.exp t
    · rw [radialPressureKernel_eq_self h]
      linarith [le_abs_self t]
    · have hq' : 0 < q := (Real.exp_pos t).trans (lt_of_not_ge h)
      rw [radialPressureKernel_eq_log (le_of_not_ge h)]
      have hh := Real.log_le_log hq' (show q ≤ 1 + q by linarith)
      linarith [abs_nonneg t]

theorem radialPressureKernel_lipschitz {q : ℝ} (hq : 0 ≤ q) :
    LipschitzWith 1 (fun t => radialPressureKernel t q) := by
  rcases eq_or_lt_of_le hq with hq0 | hq0
  · have he : (fun t => radialPressureKernel t q) = id := by
      funext t
      exact radialPressureKernel_eq_self (by rw [← hq0]; exact (Real.exp_pos t).le)
    rw [he]
    exact LipschitzWith.id
  · have he : (fun t => radialPressureKernel t q) = (fun t => max t (Real.log q)) :=
      funext (fun t => radialPressureKernel_eq_max hq0)
    rw [he]
    exact LipschitzWith.id.max_const (Real.log q)

theorem radialPressureKernel_hasRightDeriv (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivWithinAt (fun s => radialPressureKernel s q) (if q ≤ Real.exp t then 1 else 0)
      (Set.Ici t) t := by
  by_cases h : q ≤ Real.exp t
  · rw [if_pos h]
    apply (hasDerivWithinAt_id t (Set.Ici t)).congr_of_mem
    · intro s hs
      exact radialPressureKernel_eq_self (h.trans (Real.exp_le_exp.mpr hs))
    · exact le_rfl
  · rw [if_neg h]
    have hq' : 0 < q := (Real.exp_pos t).trans (lt_of_not_ge h)
    have ht : t < Real.log q := (Real.lt_log_iff_exp_lt hq').mpr (lt_of_not_ge h)
    have he : (fun s => radialPressureKernel s q) =ᶠ[nhds t] (fun _ => Real.log q) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact radialPressureKernel_eq_log ((Real.lt_log_iff_exp_lt hq').mp hs).le
    exact ((hasDerivAt_const t (Real.log q)).congr_of_eventuallyEq he).hasDerivWithinAt

theorem radialPressureKernel_slope_norm_le (t s : ℝ) (hst : s ≠ t) {q : ℝ} (hq : 0 ≤ q) :
    ‖slope (fun r => radialPressureKernel r q) t s‖ ≤ 1 := by
  rw [slope_def_field, norm_div, Real.norm_eq_abs (s - t)]
  apply (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hst))).mpr
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, Real.norm_eq_abs] using!
    (radialPressureKernel_lipschitz hq).dist_le_mul s t

end EllipticLaw.Section4
