module

public import EllipticLaw.Appendix.EllipticPotentialIntegrability
public import EllipticLaw.Appendix.LogTransportRate

/-! # Continuity of the actual ellipse potential, including points on the real axis -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem horizontalEllipticPotential_holder {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z y : ℂ) (hd : ‖z-y‖ ≤ 1) :
    |horizontalEllipticPotential ρ z-horizontalEllipticPotential ρ y| ≤
      (1+ellipseDensity ρ*Real.pi)*‖z-y‖^(2/3:ℝ) := by
  have := horizontalEllipticMeasure_probability hρ hρ1
  have hC : 0 ≤ ellipseDensity ρ*Real.pi := mul_nonneg (ellipseDensity_nonneg ρ) Real.pi_pos.le
  have hiZ := horizontalEllipticPotential_integrable hρ hρ1 z
  have hiY := horizontalEllipticPotential_integrable hρ hρ1 y
  have hErr : (∫ v, ‖(z-v)-(y-v)‖^2 ∂horizontalEllipticMeasure ρ) ≤ (1:ℝ)^2*‖z-y‖^2 := by
    have he (v : ℂ) : (z-v)-(y-v) = z-y := by ring
    simp_rw [he]
    simp
  have hh := log_transport_power_bound
    (by fun_prop : Measurable (fun v : ℂ => z-v)) (by fun_prop : Measurable (fun v : ℂ => y-v))
    (horizontalEllipticMeasure_sub_memLp hρ hρ1 z) (horizontalEllipticMeasure_sub_memLp hρ hρ1 y)
    hC (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg (z-y)) hd
    (horizontalEllipticMeasure_smallBall ρ z) (horizontalEllipticMeasure_smallBall ρ y) hErr
  have hAbs : |horizontalEllipticPotential ρ z-horizontalEllipticPotential ρ y| ≤
      ∫ v, |Real.log ‖z-v‖-Real.log ‖y-v‖| ∂horizontalEllipticMeasure ρ := by
    unfold horizontalEllipticPotential
    rw [← integral_sub hiZ hiY]
    exact abs_integral_le_integral_abs
  norm_num only [show (2:ℝ)/(2+1) = 2/3 by norm_num] at hh
  have hConst : (1:ℝ)+2*(ellipseDensity ρ*Real.pi)/2 = 1+ellipseDensity ρ*Real.pi := by ring
  rw [hConst] at hh
  exact hAbs.trans hh

theorem horizontalEllipticPotential_continuous {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous (horizontalEllipticPotential ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hNorm : Continuous (fun w : ℂ => ‖w-z‖) := by fun_prop
  have h0 := hNorm.tendsto z
  simp only [sub_self,norm_zero] at h0
  have hLim : Tendsto (fun w : ℂ => (1+ellipseDensity ρ*Real.pi)*‖w-z‖^(2/3:ℝ)) (nhds z) (nhds 0) := by
    simpa only [mul_zero] using (h0.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 2/3)).const_mul (1+ellipseDensity ρ*Real.pi)
  apply squeeze_zero' (Eventually.of_forall (fun w => norm_nonneg (horizontalEllipticPotential ρ w-horizontalEllipticPotential ρ z))) _ hLim
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  have hd : ‖w-z‖ ≤ 1 := by
    exact le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hw)
  simpa only [Real.norm_eq_abs] using horizontalEllipticPotential_holder hρ hρ1 w z hd

end EllipticLaw
