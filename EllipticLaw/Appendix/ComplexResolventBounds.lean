module

public import EllipticLaw.Basic

/-!
# Appendix A.1-A.2: scalar estimates for finite matching resolvents
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

theorem complex_im_le_norm (z : ℂ) : z.im ≤ ‖z‖ :=
  (le_abs_self z.im).trans (Complex.abs_im_le_norm z)

theorem inverse_im_nonpos_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : (z⁻¹).im ≤ 0 := by
  rw [Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Complex.normSq_nonneg z)

theorem inverse_norm_le_of_pos_le_norm {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : c ≤ ‖z‖) :
    ‖z⁻¹‖ ≤ 1 / c := by
  rw [norm_inv, one_div]
  exact inv_anti₀ hc hz

theorem inverse_norm_le_of_im_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : c ≤ z.im) :
    ‖z⁻¹‖ ≤ 1 / c := inverse_norm_le_of_pos_le_norm hc (hz.trans (complex_im_le_norm z))

theorem weighted_denominator_im {α : Type*} (K : Finset α) (w : α → ℝ) (q : α → ℂ)
    (hw : ∀ j ∈ K, 0 ≤ w j) (hq : ∀ j ∈ K, (q j).im ≤ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) :
    z.im ≤ (z - (ρ : ℂ) * ∑ j ∈ K, (w j : ℂ) * q j).im := by
  have hs : (∑ j ∈ K, w j * (q j).im) ≤ 0 :=
    Finset.sum_nonpos (fun j hj => mul_nonpos_of_nonneg_of_nonpos (hw j hj) (hq j hj))
  have hp := mul_nonpos_of_nonneg_of_nonpos hρ hs
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum]
  linarith

theorem weighted_norm_sum_le {α : Type*} (K : Finset α) (w : α → ℝ) (q : α → ℂ)
    (hw : ∀ j ∈ K, 0 ≤ w j) (hrow : ∑ j ∈ K, w j ≤ 1)
    {c : ℝ} (hc : 0 < c) (hq : ∀ j ∈ K, ‖q j‖ ≤ 1 / c) :
    ‖∑ j ∈ K, (w j : ℂ) * q j‖ ≤ 1 / c := by
  calc
    _ ≤ ∑ j ∈ K, ‖(w j : ℂ) * q j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ K, w j * (1 / c) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left (hq j hj) (hw j hj)
    _ = (∑ j ∈ K, w j) * (1 / c) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (1 / c) := mul_le_mul_of_nonneg_right hrow (one_div_nonneg.mpr hc.le)
    _ = _ := one_mul _

theorem weighted_denominator_norm {α : Type*} (K : Finset α) (w : α → ℝ) (q : α → ℂ)
    (hw : ∀ j ∈ K, 0 ≤ w j) (hrow : ∑ j ∈ K, w j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) (hz : 2 * Real.sqrt ρ < ‖z‖)
    (hq : ∀ j ∈ K, ‖q j‖ ≤ 1 / (‖z‖ - Real.sqrt ρ)) :
    ‖z‖ - Real.sqrt ρ ≤ ‖z - (ρ : ℂ) * ∑ j ∈ K, (w j : ℂ) * q j‖ := by
  have hb := Real.sqrt_nonneg ρ
  have hc : 0 < ‖z‖ - Real.sqrt ρ := by linarith
  have hsum := weighted_norm_sum_le K w q hw hrow hc hq
  have hratio : ρ / (‖z‖ - Real.sqrt ρ) ≤ Real.sqrt ρ := by
    apply (div_le_iff₀ hc).mpr
    have hsq := Real.sq_sqrt hρ
    nlinarith
  have hcor : ‖(ρ : ℂ) * ∑ j ∈ K, (w j : ℂ) * q j‖ ≤ Real.sqrt ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    exact (mul_le_mul_of_nonneg_left hsum hρ).trans (by simpa [div_eq_mul_inv] using hratio)
  have hrev := norm_sub_norm_le z ((ρ : ℂ) * ∑ j ∈ K, (w j : ℂ) * q j)
  linarith

end EllipticLaw
