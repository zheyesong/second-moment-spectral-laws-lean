module

public import EllipticLaw.Appendix.LinearSublevel

/-! # Appendix A.3: a quadratic with a large linear part on an interval -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem quadratic_difference_norm_lower (a b c : ℂ) {R m t u : ℝ}
    (ht : |t| ≤ R) (hu : |u| ≤ R) (hm : m ≤ ‖b‖ - 2 * R * ‖a‖) :
    m * |t - u| ≤ ‖(a * (t : ℂ) ^ 2 + b * (t : ℂ) + c) -
      (a * (u : ℂ) ^ 2 + b * (u : ℂ) + c)‖ := by
  have habs : |t + u| ≤ 2 * R := (abs_add_le t u).trans (by linarith)
  have hA : ‖a * ((t + u : ℝ) : ℂ)‖ ≤ 2 * R * ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left habs (norm_nonneg a)]
  have htri : ‖b‖ ≤ ‖a * ((t + u : ℝ) : ℂ) + b‖ + ‖a * ((t + u : ℝ) : ℂ)‖ := by
    simpa only [add_sub_cancel_left] using
      norm_sub_le (a * ((t + u : ℝ) : ℂ) + b) (a * ((t + u : ℝ) : ℂ))
  have hlow : m ≤ ‖a * ((t + u : ℝ) : ℂ) + b‖ := by linarith
  have he : (a * (t : ℂ) ^ 2 + b * (t : ℂ) + c) -
      (a * (u : ℂ) ^ 2 + b * (u : ℂ) + c) =
      ((t - u : ℝ) : ℂ) * (a * ((t + u : ℝ) : ℂ) + b) := by
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlow (abs_nonneg (t - u))

theorem quadratic_interval_sublevel_volume_le (a b c : ℂ) {R m s : ℝ}
    (hm : 0 < m) (hslope : m ≤ ‖b‖ - 2 * R * ‖a‖) :
    volume {t : ℝ | t ∈ Set.Icc (-R) R ∧ ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ s} ≤
      ENNReal.ofReal (4 * s / m) := by
  let E : Set ℝ := {t | t ∈ Set.Icc (-R) R ∧ ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ s}
  by_cases hE : E.Nonempty
  · obtain ⟨u, hu⟩ := hE
    have hsub : E ⊆ Set.Icc (u - 2 * s / m) (u + 2 * s / m) := by
      intro t ht
      have htR : |t| ≤ R := abs_le.mpr ht.1
      have huR : |u| ≤ R := abs_le.mpr hu.1
      have hlow := quadratic_difference_norm_lower a b c htR huR hslope
      have hupp := norm_sub_le (a * (t : ℂ) ^ 2 + b * (t : ℂ) + c)
        (a * (u : ℂ) ^ 2 + b * (u : ℂ) + c)
      have hd : |t - u| ≤ 2 * s / m := (le_div_iff₀ hm).mpr (by nlinarith [ht.2, hu.2])
      have habs := abs_le.mp hd
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    calc
      volume E ≤ volume (Set.Icc (u - 2 * s / m) (u + 2 * s / m)) := measure_mono hsub
      _ = _ := by
        rw [Real.volume_Icc]
        congr 1
        ring
  · have hz : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    change volume E ≤ _
    rw [hz, measure_empty]
    exact zero_le

end EllipticLaw
