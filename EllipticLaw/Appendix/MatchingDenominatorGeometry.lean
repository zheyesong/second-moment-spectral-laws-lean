module

public import EllipticLaw.Appendix.MatchingRootBounds

/-! # Imaginary-part and real-part control of matching denominators -/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

theorem matchingDenominator_conj_real (S : Profile ι) (ρ : ℝ)
    (J : Finset ι) (i : ι) (z : ℂ) :
    matchingDenominator S (ρ : ℂ) J i (conj z) = conj (matchingDenominator S (ρ : ℂ) J i z) := by
  simp only [matchingDenominator, matchingValue_conj_real, map_sub, map_mul, map_sum,
    map_div₀, Complex.conj_ofReal]

theorem matchingDenominator_im_ge (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : ℂ} (hz : 0 < z.im) (J : Finset ι) (i : ι) :
    z.im ≤ (matchingDenominator S (ρ : ℂ) J i z).im := by
  have hk := matchingValue_upper_half_plane S hS hsym ρ hρ z hz (J.erase i)
  exact weighted_denominator_im (J.erase i) (fun j => S i j)
    (fun j => matchingValue S (ρ : ℂ) ((J.erase i).erase j) z /
      matchingValue S (ρ : ℂ) (J.erase i) z)
    (fun j _ => hS i j) (fun j hj => (hk.2 j hj).1) hρ z

theorem matchingDenominator_abs_im_ge (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : ℂ) (J : Finset ι) (i : ι) :
    |z.im| ≤ |(matchingDenominator S (ρ : ℂ) J i z).im| := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hc : 0 < (conj z).im := by simpa only [Complex.conj_im] using neg_pos.mpr hz
    have hh := matchingDenominator_im_ge S hS hsym hρ hc J i
    rw [matchingDenominator_conj_real, Complex.conj_im, Complex.conj_im] at hh
    rw [abs_of_neg hz]
    exact (by linarith : -z.im ≤ -(matchingDenominator S (ρ : ℂ) J i z).im).trans
      (neg_le_abs _)
  · rw [hz, abs_zero]
    exact abs_nonneg _
  · have hh := matchingDenominator_im_ge S hS hsym hρ hz J i
    rw [abs_of_pos hz]
    exact hh.trans (le_abs_self _)

variable [Fintype ι]

theorem matchingDenominator_exterior_correction_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : 2 * Real.sqrt ρ < ‖z‖)
    (J : Finset ι) (i : ι) :
    ‖z - matchingDenominator S (ρ : ℂ) J i z‖ ≤ Real.sqrt ρ := by
  have hb := Real.sqrt_nonneg ρ
  have hc : 0 < ‖z‖ - Real.sqrt ρ := by linarith
  have hk := matchingValue_exterior_disk S hS hsym hrow ρ hρ z hz (J.erase i)
  have hsum := weighted_norm_sum_le (J.erase i) (fun j => S i j)
    (fun j => matchingValue S (ρ : ℂ) ((J.erase i).erase j) z /
      matchingValue S (ρ : ℂ) (J.erase i) z)
    (fun j _ => hS i j) (profile_subsum_le_one S hS hrow i (J.erase i)) hc hk.2
  have hratio : ρ / (‖z‖ - Real.sqrt ρ) ≤ Real.sqrt ρ := by
    apply (div_le_iff₀ hc).mpr
    have hsq := Real.sq_sqrt hρ
    nlinarith
  unfold matchingDenominator
  rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
  exact (mul_le_mul_of_nonneg_left hsum hρ).trans (by simpa only [div_eq_mul_inv, one_mul] using hratio)

theorem matchingDenominator_exterior_real_difference_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : 2 * Real.sqrt ρ < ‖z‖)
    (J : Finset ι) (i : ι) :
    |z.re - (matchingDenominator S (ρ : ℂ) J i z).re| ≤ Real.sqrt ρ := by
  have hh := matchingDenominator_exterior_correction_bound S hS hsym hrow hρ hz J i
  exact (Complex.abs_re_le_norm _).trans hh

end EllipticLaw
