module

public import EllipticLaw.Appendix.EllipseStretch
public import EllipticLaw.Appendix.DiskLogKernel
public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! # The exact circle average of an elliptic logarithmic kernel -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem circleAverage_zero_radius_scaling (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage f 0 r = Real.circleAverage (fun u => f ((r:ℂ)*u)) 0 1 := by
  unfold Real.circleAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change f (circleMap 0 r θ) = f ((r:ℂ)*circleMap 0 1 θ)
  rw [circleMap_zero,circleMap_zero]
  simp

theorem ellipse_circle_kernel_root_norm (ρ r : ℝ) (z a b ζ : ℂ)
    (hSum : (r:ℂ)*(a+b) = z) (hProd : a*b = (ρ:ℂ)) (hζ : ‖ζ‖ = 1) :
    ‖z-ellipseStretch ρ ((r:ℂ)*ζ)‖ = ‖(-(r:ℂ))*(ζ-a)*(ζ-b)‖ := by
  have hConj : starRingEnd ℂ ζ*ζ = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hζ]
    norm_num
  have he : (z-ellipseStretch ρ ((r:ℂ)*ζ))*ζ = (-(r:ℂ))*(ζ-a)*(ζ-b) := by
    rw [ellipseStretch_eq_complex,map_mul,Complex.conj_ofReal,← hSum,← hProd]
    linear_combination -(r:ℂ)*(a*b)*hConj
  have hn := congrArg norm he
  simpa only [norm_mul,hζ,mul_one] using hn

theorem ellipse_circleAverage_factorized (ρ : ℝ) {r : ℝ} (hr : 0 < r) (z a b : ℂ)
    (hSum : (r:ℂ)*(a+b) = z) (hProd : a*b = (ρ:ℂ)) :
    Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ u‖) 0 r =
      Real.log r+Real.log (max 1 ‖a‖)+Real.log (max 1 ‖b‖) := by
  rw [circleAverage_zero_radius_scaling]
  have hAvg : Real.circleAverage (fun u => Real.log ‖z-ellipseStretch ρ ((r:ℂ)*u)‖) 0 1 =
      Real.circleAverage (fun u => Real.log ‖(-(r:ℂ))*(u-a)*(u-b)‖) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro ζ hζ
    have hn : ‖ζ‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hζ
    change Real.log ‖z-ellipseStretch ρ ((r:ℂ)*ζ)‖ = Real.log ‖(-(r:ℂ))*(ζ-a)*(ζ-b)‖
    rw [ellipse_circle_kernel_root_norm ρ r z a b ζ hSum hProd hn]
  rw [hAvg]
  have hPoly : Real.circleAverage (fun u => Real.log ‖(-(r:ℂ))*(u-a)*(u-b)‖) 0 1 =
      (C (-(r:ℂ))*((X-C a)*(X-C b))).logMahlerMeasure := by
    rw [logMahlerMeasure_def]
    simp only [eval_mul,eval_C,eval_sub,eval_X,mul_assoc]
  rw [hPoly,logMahlerMeasure_C_mul (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
    (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
    logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))]
  simp only [logMahlerMeasure_def,eval_sub,eval_X,eval_C]
  rw [circleAverage_log_norm_sub_eq_log_max a zero_lt_one,circleAverage_log_norm_sub_eq_log_max b zero_lt_one,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  ring

end EllipticLaw
