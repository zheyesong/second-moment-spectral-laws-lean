module

public import EllipticLaw.Section4.UniformAngles

/-! # Uniform absolute circle-log bounds and Fubini for compact laws -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem circle_log_kernel_abs_integral_bound (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ θ : ℝ, |Real.log ‖circleMap 0 r θ - w‖| ∂uniformAngleMeasure) ≤
      2 * (r + ‖w‖) - Real.log r := by
  let F := fun θ : ℝ => Real.log ‖circleMap 0 r θ - w‖
  have hi : Integrable F uniformAngleMeasure := circle_log_kernel_angle_integrable w r
  have hm : Measurable F := by fun_prop
  have hb (θ : ℝ) : max 0 (F θ) ≤ r + ‖w‖ := by
    apply max_le (add_nonneg hr.le (norm_nonneg _))
    exact (Real.log_le_self (norm_nonneg _)).trans
      ((norm_sub_le (circleMap 0 r θ) w).trans_eq (by rw [norm_circleMap_zero, abs_of_pos hr]))
  have hp : Integrable (fun θ => max 0 (F θ)) uniformAngleMeasure :=
    (integrable_const (r + ‖w‖)).mono_nonneg (measurable_const.max hm).aestronglyMeasurable
      (ae_of_all _ (fun _ => le_max_left _ _)) (ae_of_all _ hb)
  have hpBound := integral_mono hp (integrable_const (r + ‖w‖)) hb
  rw [integral_const, probReal_univ, one_smul] at hpBound
  have he : (fun θ => |F θ|) = (fun θ => 2 * max 0 (F θ) - F θ) := by
    funext θ
    by_cases h : 0 ≤ F θ
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_left (le_of_not_ge h)]; ring
  have hLog : (∫ θ, F θ ∂uniformAngleMeasure) = Real.log (max r ‖w‖) := integral_circle_log_kernel_angle w hr
  have hLower : Real.log r ≤ Real.log (max r ‖w‖) := Real.log_le_log hr (le_max_left _ _)
  change (∫ θ, |F θ| ∂uniformAngleMeasure) ≤ _
  rw [he, integral_sub (hp.const_mul 2) hi, integral_const_mul, hLog]
  linarith

theorem compact_circle_log_kernel_prod_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℂ × ℝ => Real.log ‖circleMap 0 r p.2 - p.1‖) (ν.prod uniformAngleMeasure) := by
  let F := fun p : ℂ × ℝ => Real.log ‖circleMap 0 r p.2 - p.1‖
  have hm : Measurable F := by fun_prop
  have hFib : ∀ᵐ w ∂ν, Integrable (fun θ => |F (w, θ)|) uniformAngleMeasure ∧
      (∫ θ, |F (w, θ)| ∂uniformAngleMeasure) ≤ 2 * (r + B) - Real.log r := by
    filter_upwards [hB] with w hw
    exact ⟨(circle_log_kernel_angle_integrable w r).abs,
      (circle_log_kernel_abs_integral_bound w hr).trans (by linarith)⟩
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound ν uniformAngleMeasure hm.abs
    (fun _ => abs_nonneg _) (fun _ => 2 * (r + B) - Real.log r) (integrable_const _) hFib
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using! hh.1)

theorem circle_average_measure_potential (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖w‖ ≤ B) {r : ℝ} (hr : 0 < r) :
    (∫ θ, measureLogPotential ν (circleMap 0 r θ) ∂uniformAngleMeasure) =
      ∫ w, Real.log (max r ‖w‖) ∂ν := by
  have hi := compact_circle_log_kernel_prod_integrable ν hB hr
  calc
    _ = ∫ w, (∫ θ, Real.log ‖circleMap 0 r θ - w‖ ∂uniformAngleMeasure) ∂ν :=
      (integral_integral_swap (f := fun w θ => Real.log ‖circleMap 0 r θ - w‖) hi).symm
    _ = _ := integral_congr_ae (ae_of_all ν (fun w => integral_circle_log_kernel_angle w hr))

end EllipticLaw.Section4
