module
public import EllipticLaw.Section4.LogMomentCircleIntegrability

/-! # Exact exterior circle means force compact support -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem ae_norm_le_of_exterior_circle_mean (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {r : ℝ} (hr : 0 < r)
    (hm : (∫ θ, measureLogPotential ν (circleMap 0 r θ) ∂uniformAngleMeasure) = Real.log r) :
    ∀ᵐ w ∂ν, ‖w‖ ≤ r := by
  have hk : Integrable (fun w : ℂ => Real.log (max r ‖w‖)) ν := by
    have h := (logmoment_circle_log_kernel_prod_integrable ν hLog hr).integral_prod_left
    apply h.congr
    exact ae_of_all ν (fun w => integral_circle_log_kernel_angle w hr)
  have hki := hk.sub (integrable_const (Real.log r))
  have hnon (w : ℂ) : 0 ≤ Real.log (max r ‖w‖) - Real.log r :=
    sub_nonneg.mpr (Real.log_le_log hr (le_max_left _ _))
  have hi0 : (∫ w, (Real.log (max r ‖w‖) - Real.log r) ∂ν) = 0 := by
    rw [integral_sub hk (integrable_const _), integral_const, probReal_univ, one_smul,
      ← circle_average_measure_potential_of_logmoment ν hLog hr, hm, sub_self]
  have hae : (fun w : ℂ => Real.log (max r ‖w‖) - Real.log r) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν hnon) hki).mp hi0
  filter_upwards [hae] with w hw
  by_contra hn
  have hn' : r < ‖w‖ := lt_of_not_ge hn
  have hh := Real.log_lt_log hr hn'
  rw [max_eq_right hn'.le] at hw
  change Real.log ‖w‖ - Real.log r = 0 at hw
  linarith

theorem compactlySupported_of_exterior_circle_mean (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {r : ℝ} (hr : 0 < r)
    (hm : (∫ θ, measureLogPotential ν (circleMap 0 r θ) ∂uniformAngleMeasure) = Real.log r) :
    ν (Metric.closedBall (0 : ℂ) r)ᶜ = 0 := by
  have h := ae_norm_le_of_exterior_circle_mean ν hLog hr hm
  rw [ae_iff] at h
  convert h using 1
  congr 1
  ext w
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq]

end EllipticLaw.Section4
