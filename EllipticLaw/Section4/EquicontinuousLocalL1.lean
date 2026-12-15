module

public import EllipticLaw.Section4.PressureLimitExistence

/-! # Local L1 convergence and a common continuity modulus imply pointwise convergence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem pointwise_zero_of_local_L1_and_common_modulus (F : ℕ → ℂ → ℝ)
    (hi : ∀ n, PlanarLocallyIntegrable (F n))
    (hLocal : ∀ T, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) T, |F n z|) atTop (nhds 0))
    (z₀ : ℂ)
    (hMod : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ n z, dist z z₀ < r → |F n z - F n z₀| ≤ ε) :
    Tendsto (fun n => F n z₀) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨r, hr, hR⟩ := hMod (η / 2) (by linarith)
  let E := Metric.ball z₀ r
  let A := (volume : Measure ℂ).real E
  let T := ‖z₀‖ + r
  have hEF : E ⊆ Metric.closedBall (0 : ℂ) T := by
    intro z hz
    have hz' : dist z z₀ < r := hz
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hh : ‖z‖ ≤ dist z z₀ + ‖z₀‖ := by
      simpa only [dist_zero_right] using! dist_triangle z z₀ 0
    dsimp only [T]
    linarith
  have hA : 0 < A := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos (volume : Measure ℂ) ⟨z₀, Metric.mem_ball_self hr⟩).ne' measure_ball_lt_top.ne
  let m := (volume : Measure ℂ).restrict E
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hSmall := (hLocal T).eventually (eventually_lt_nhds (show 0 < (η / 2) * A by positivity))
  filter_upwards [hSmall] with n hn
  rw [Real.dist_eq, sub_zero]
  by_contra hBad
  have hBig : η ≤ |F n z₀| := le_of_not_gt hBad
  have hPoint : ∀ᵐ z ∂m, η / 2 ≤ |F n z| := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have he := hR n z hz
    have ht := abs_sub_le (F n z₀) (F n z) 0
    rw [sub_zero, sub_zero, abs_sub_comm (F n z₀) (F n z)] at ht
    linarith
  have hiE := ((hi n T).mono_set hEF).abs
  have hh := integral_mono_ae (integrable_const (η / 2)) hiE hPoint
  rw [integral_const, smul_eq_mul] at hh
  have hMass : m.real Set.univ = A := by simp only [m, A, Measure.real, Measure.restrict_apply_univ]
  rw [hMass] at hh
  have hLarge := integral_mono_measure (Measure.restrict_mono_set (volume : Measure ℂ) hEF)
    (ae_of_all _ (fun z => abs_nonneg (F n z))) (hi n T).abs
  change (∫ z in E, |F n z|) ≤ ∫ z in Metric.closedBall (0 : ℂ) T, |F n z| at hLarge
  change A * (η / 2) ≤ ∫ z in E, |F n z| at hh
  linarith

end EllipticLaw.Section4
