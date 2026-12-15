module

public import EllipticLaw.Appendix.QuadraticSublevel

/-! # Appendix A.3: one-dimensional linear sublevel sets have controlled length -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem linear_sublevel_volume_le (a b : ℂ) (ha : a ≠ 0) {s : ℝ} :
    volume {t : ℝ | ‖a * (t : ℂ) + b‖ ≤ s} ≤ ENNReal.ofReal (2 * s / ‖a‖) := by
  let z := -b / a
  have hfactor (t : ℝ) : a * (t : ℂ) + b = a * ((t : ℂ) - z) := by
    dsimp only [z]
    field_simp [ha]
    ring
  have hsub : {t : ℝ | ‖a * (t : ℂ) + b‖ ≤ s} ⊆
      Set.Icc (z.re - s / ‖a‖) (z.re + s / ‖a‖) := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have hh : ‖(t : ℂ) - z‖ ≤ s / ‖a‖ := by
      apply (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr
      rw [hfactor, norm_mul] at ht
      simpa only [mul_comm] using ht
    exact real_mem_interval_of_complex_distance hh
  calc
    _ ≤ volume (Set.Icc (z.re - s / ‖a‖) (z.re + s / ‖a‖)) := measure_mono hsub
    _ = _ := by
      rw [Real.volume_Icc]
      congr 1
      ring

end EllipticLaw
