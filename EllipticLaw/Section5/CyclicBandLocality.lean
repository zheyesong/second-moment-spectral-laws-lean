module

public import EllipticLaw.Section5.PeriodicBandStepCounts
public import Mathlib.Tactic.FinCases

/-! # A cycle band is an ordinary interval band away from the wraparound boundary -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cyclic_band_index_local {n W : ℕ} (i j : Fin (n + 1))
    (hLower : W < i.val) (hUpper : i.val + W < n + 1)
    (hBand : cyclicStepDistance n (j - i) ≤ W) :
    i.val ≤ j.val + W ∧ j.val ≤ i.val + W := by
  simp only [cyclicStepDistance, neg_sub] at hBand
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite j i
  have h2 := Fin.intCast_val_sub_eq_sub_add_ite i j
  rcases min_le_iff.mp hBand with hBand | hBand
  all_goals split_ifs at h1 h2 <;> fin_omega

theorem cyclic_band_normalized_local {n W : ℕ} (i j : Fin (n + 1))
    (hLower : W < i.val) (hUpper : i.val + W < n + 1)
    (hBand : cyclicStepDistance n (j - i) ≤ W) :
    |j.val / (n + 1 : ℝ) - i.val / (n + 1 : ℝ)| ≤ W / (n + 1 : ℝ) := by
  obtain ⟨h1, h2⟩ := cyclic_band_index_local i j hLower hUpper hBand
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [← sub_div, abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  apply abs_le.mpr
  have h1R : (i.val : ℝ) ≤ j.val + W := by exact_mod_cast h1
  have h2R : (j.val : ℝ) ≤ i.val + W := by exact_mod_cast h2
  constructor <;> linarith

end EllipticLaw.Section5
