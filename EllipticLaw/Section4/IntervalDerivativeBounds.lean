module

public import EllipticLaw.Section4.DysonPotentialDerivative

/-! # Finite increment bounds from derivatives on the unit interval -/

@[expose] public section
noncomputable section
open Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem unit_interval_increment_nonneg (F f : ℝ → ℝ)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) : 0 ≤ F 1 - F 0 := by
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn F (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Icc 0 1) hc
    · intro t ht
      exact (hF t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hf t (interior_subset ht)
  have hh := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_le_one
  linarith

theorem unit_interval_increment_bounds (F f : ℝ → ℝ) {C : ℝ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ C) :
    0 ≤ F 1 - F 0 ∧ F 1 - F 0 ≤ C := by
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn F (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Icc 0 1) hc
    · intro t ht
      exact (hF t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact (hf t (interior_subset ht)).1
  have hl := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_le_one
  have hu := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hF t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf t ⟨ht.1, ht.2.le⟩).1]
      exact (hf t ⟨ht.1, ht.2.le⟩).2)
  exact ⟨by linarith, (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hu)⟩

end EllipticLaw.Section4
