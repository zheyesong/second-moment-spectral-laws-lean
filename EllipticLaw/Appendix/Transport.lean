module

public import EllipticLaw.Basic

/-!
# Appendix A.4: clipping logarithms and balancing the transport error

These are the deterministic ingredients of (3.11). The probabilistic small-ball
and star-coupling estimates remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

theorem log_sub_le_abs_div {δ x y : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ x) (hy : δ ≤ y) :
    Real.log x - Real.log y ≤ |x - y| / δ := by
  have hx₀ : 0 < x := hδ.trans_le hx
  have hy₀ : 0 < y := hδ.trans_le hy
  by_cases hxy : x ≤ y
  · have hlog := Real.log_le_log hx₀ hxy
    exact (sub_nonpos.mpr hlog).trans (div_nonneg (abs_nonneg _) hδ.le)
  · have hyx : y ≤ x := (le_of_not_ge hxy)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)
    rw [Real.log_div hx₀.ne' hy₀.ne'] at hlog
    have heq : x / y - 1 = (x - y) / y := by field_simp
    rw [heq] at hlog
    exact hlog.trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hδ hy)

theorem abs_log_sub_le_div {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  apply abs_le.mpr
  constructor
  · have h := log_sub_le_abs_div hδ hy hx
    rw [abs_sub_comm y x] at h
    linarith
  · exact log_sub_le_abs_div hδ hx hy

def clippedLog (δ : ℝ) (z : ℂ) : ℝ := Real.log (max ‖z‖ δ)

/-- The clipped logarithm is `δ⁻¹`-Lipschitz, as used in Proposition 3.6. -/
theorem clippedLog_lipschitz {δ : ℝ} (hδ : 0 < δ) (z w : ℂ) :
    |clippedLog δ z - clippedLog δ w| ≤ ‖z - w‖ / δ := by
  apply (abs_log_sub_le_div hδ (le_max_right _ _) (le_max_right _ _)).trans
  exact div_le_div_of_nonneg_right
    ((abs_max_sub_max_le_abs ‖z‖ ‖w‖ δ).trans (abs_norm_sub_norm_le z w)) hδ.le

/-- The exponent `1/49` in (3.11) comes from `1/48` in Lemma A.2. -/
theorem transport_cutoff_balance {d : ℝ} (hd : 0 < d) :
    d / d ^ (48 / 49 : ℝ) + (d ^ (48 / 49 : ℝ)) ^ (1 / 48 : ℝ) =
      2 * d ^ (1 / 49 : ℝ) := by
  have hfirst : d / d ^ (48 / 49 : ℝ) = d ^ (1 / 49 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_sub hd]
    norm_num
  have hsecond : (d ^ (48 / 49 : ℝ)) ^ (1 / 48 : ℝ) = d ^ (1 / 49 : ℝ) := by
    rw [← Real.rpow_mul hd.le]
    norm_num
  rw [hfirst, hsecond]
  ring

theorem transport_cutoff_pos {d : ℝ} (hd : 0 < d) : 0 < d ^ (48 / 49 : ℝ) :=
  Real.rpow_pos_of_pos hd _

theorem transport_cutoff_lt_one {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    d ^ (48 / 49 : ℝ) < 1 := by
  exact Real.rpow_lt_one hd₀.le hd₁ (by norm_num)

end EllipticLaw
