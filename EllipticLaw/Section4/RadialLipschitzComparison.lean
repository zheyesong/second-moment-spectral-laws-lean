module

public import EllipticLaw.Section4.EquicontinuousLocalL1

/-! # Local planar convergence controls uniformly Lipschitz radial pressures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def squaredLogRadius (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2)

theorem squaredLogRadius_continuousAt {z : ℂ} (hz : z ≠ 0) : ContinuousAt squaredLogRadius z := by
  change ContinuousAt (fun w : ℂ => Real.log (‖w‖ ^ 2)) z
  exact (show ContinuousAt (fun w : ℂ => ‖w‖ ^ 2) z by fun_prop).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

theorem squaredLogRadius_exp (t : ℝ) : squaredLogRadius (Real.exp (t / 2) : ℂ) = t := by
  simp only [squaredLogRadius, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [pow_two, ← Real.exp_add, Real.log_exp]
  ring

theorem exp_half_squaredLogRadius {z : ℂ} (hz : z ≠ 0) : Real.exp (squaredLogRadius z / 2) = ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : squaredLogRadius z / 2 = Real.log ‖z‖ := by
    unfold squaredLogRadius
    rw [Real.log_pow]
    ring
  rw [he, Real.exp_log hn]

theorem radialLogPressure_lipschitz (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    LipschitzWith 1 (radialLogPressure ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  unfold radialLogPressure
  rw [← integral_sub (radialPressureKernel_integrable ν hLog t) (radialPressureKernel_integrable ν hLog s)]
  have hh := norm_integral_le_integral_norm
    (fun w : ℂ => radialPressureKernel t (‖w‖ ^ 2) - radialPressureKernel s (‖w‖ ^ 2)) (μ := ν)
  simp only [Real.norm_eq_abs] at hh
  have hi := ((radialPressureKernel_integrable ν hLog t).sub (radialPressureKernel_integrable ν hLog s)).abs
  have hb := integral_mono hi (integrable_const |t - s|) (fun w => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using!
      (radialPressureKernel_lipschitz (sq_nonneg ‖w‖)).dist_le_mul t s)
  rw [integral_const, probReal_univ, one_smul] at hb
  exact hh.trans hb

theorem radial_lipschitz_pointwise_difference_of_local_L1
    (H K : ℕ → ℝ → ℝ) (hH : ∀ n, LipschitzWith 1 (H n)) (hK : ∀ n, LipschitzWith 1 (K n))
    (hi : ∀ n, PlanarLocallyIntegrable (fun z => H n (squaredLogRadius z) - K n (squaredLogRadius z)))
    (hLocal : ∀ T, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) T,
      |H n (squaredLogRadius z) - K n (squaredLogRadius z)|) atTop (nhds 0)) (t : ℝ) :
    Tendsto (fun n => H n t - K n t) atTop (nhds 0) := by
  let z₀ : ℂ := (Real.exp (t / 2) : ℂ)
  have hz₀ : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hMod : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ n z,
      dist z z₀ < r → |(H n (squaredLogRadius z) - K n (squaredLogRadius z)) -
        (H n (squaredLogRadius z₀) - K n (squaredLogRadius z₀))| ≤ ε := by
    intro ε hε
    obtain ⟨r, hr, hR⟩ := Metric.continuousAt_iff.mp (squaredLogRadius_continuousAt hz₀) (ε / 2) (by positivity)
    refine ⟨r, hr, ?_⟩
    intro n z hz
    have hh := ((hH n).sub (hK n)).dist_le_mul (squaredLogRadius z) (squaredLogRadius z₀)
    have he := hR hz
    simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_one] at hh he
    linarith
  have hh := pointwise_zero_of_local_L1_and_common_modulus _ hi hLocal z₀ hMod
  simpa only [z₀, squaredLogRadius_exp] using! hh

end EllipticLaw.Section4
