module

public import EllipticLaw.Appendix.PowerSmallBall

/-! # Appendix A.3: quantitative one-dimensional quadratic sublevel bounds -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem real_mem_interval_of_complex_distance {t r : ℝ} {z : ℂ}
    (h : ‖(t : ℂ) - z‖ ≤ r) : t ∈ Set.Icc (z.re - r) (z.re + r) := by
  have hr := (Complex.abs_re_le_norm ((t : ℂ) - z)).trans h
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  have hh := abs_le.mp hr
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem quadratic_factor_sublevel_close {a z w : ℂ} (ha : a ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    {t : ℝ} (ht : ‖a * ((t : ℂ) - z) * ((t : ℂ) - w)‖ ≤ s) :
    ‖(t : ℂ) - z‖ ≤ Real.sqrt (s / ‖a‖) ∨ ‖(t : ℂ) - w‖ ≤ Real.sqrt (s / ‖a‖) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let r := Real.sqrt (s / ‖a‖)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = s / ‖a‖ := Real.sq_sqrt (div_nonneg hs ha0.le)
  have hp : ‖(t : ℂ) - z‖ * ‖(t : ℂ) - w‖ ≤ s / ‖a‖ := by
    apply (le_div_iff₀ ha0).mpr
    simpa only [norm_mul, mul_assoc, mul_comm, mul_left_comm] using ht
  by_cases hz : ‖(t : ℂ) - z‖ ≤ r
  · exact Or.inl hz
  · right
    by_contra hw
    have hzr := lt_of_not_ge hz
    have hwr := lt_of_not_ge hw
    have h1 := mul_le_mul_of_nonneg_right hzr.le hr
    have h2 := mul_lt_mul_of_pos_left hwr (hr.trans_lt hzr)
    nlinarith

theorem quadratic_factor_sublevel_volume_le {a z w : ℂ} (ha : a ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    volume {t : ℝ | ‖a * ((t : ℂ) - z) * ((t : ℂ) - w)‖ ≤ s} ≤
      ENNReal.ofReal (4 * Real.sqrt (s / ‖a‖)) := by
  let r := Real.sqrt (s / ‖a‖)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsub : {t : ℝ | ‖a * ((t : ℂ) - z) * ((t : ℂ) - w)‖ ≤ s} ⊆
      Set.Icc (z.re - r) (z.re + r) ∪ Set.Icc (w.re - r) (w.re + r) := by
    intro t ht
    rcases quadratic_factor_sublevel_close ha hs ht with hz | hw
    · exact Or.inl (real_mem_interval_of_complex_distance hz)
    · exact Or.inr (real_mem_interval_of_complex_distance hw)
  calc
    _ ≤ volume (Set.Icc (z.re - r) (z.re + r) ∪ Set.Icc (w.re - r) (w.re + r)) := measure_mono hsub
    _ ≤ volume (Set.Icc (z.re - r) (z.re + r)) + volume (Set.Icc (w.re - r) (w.re + r)) := measure_union_le _ _
    _ = ENNReal.ofReal (4 * r) := by
      rw [Real.volume_Icc, Real.volume_Icc]
      have h1 : z.re + r - (z.re - r) = 2 * r := by ring
      have h2 : w.re + r - (w.re - r) = 2 * r := by ring
      rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem complex_quadratic_factorization (a b c : ℂ) (ha : a ≠ 0) :
    ∃ z w : ℂ, ∀ t : ℂ, a * t ^ 2 + b * t + c = a * (t - z) * (t - w) := by
  let q := Complex.sqrt (b ^ 2 - 4 * a * c)
  refine ⟨(-b + q) / (2 * a), (-b - q) / (2 * a), fun t => ?_⟩
  have hq : q ^ 2 = b ^ 2 - 4 * a * c := by
    simpa only [q, Complex.sqrt] using! Complex.cpow_ofNat_inv_pow (b ^ 2 - 4 * a * c) 2
  field_simp [ha]
  linear_combination hq

theorem quadratic_sublevel_volume_le (a b c : ℂ) (ha : a ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    volume {t : ℝ | ‖a * (t : ℂ) ^ 2 + b * (t : ℂ) + c‖ ≤ s} ≤
      ENNReal.ofReal (4 * Real.sqrt (s / ‖a‖)) := by
  obtain ⟨z, w, hfactor⟩ := complex_quadratic_factorization a b c ha
  simp_rw [hfactor]
  exact quadratic_factor_sublevel_volume_le ha hs

end EllipticLaw
