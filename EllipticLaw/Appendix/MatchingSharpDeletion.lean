module

public import EllipticLaw.Appendix.MatchingDenominatorGeometry
public import EllipticLaw.Appendix.FocalSegmentDistance
public import EllipticLaw.Appendix.MatchingSetDeletion

/-! # The sharp distance-to-focal-segment deletion coefficient -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem matchingDenominator_norm_ge_focal_distance (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) (J : Finset ι) (i : ι) :
    Metric.infDist z (focalSegment ρ) ≤ ‖matchingDenominator S (ρ : ℂ) J i z‖ := by
  apply infDist_focalSegment_le_norm
    z (matchingDenominator S (ρ : ℂ) J i z)
    (matchingDenominator_abs_im_ge S hS hsym hρ z J i)
  intro hz
  have hn : 2 * Real.sqrt ρ < ‖z‖ := hz.trans_le (Complex.abs_re_le_norm z)
  exact matchingDenominator_exterior_real_difference_bound S hS hsym hrow hρ hn J i

theorem matching_distance_deletion_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (J : Finset ι) (i : ι) (hi : i ∈ J) :
    Metric.infDist z (focalSegment ρ) * ‖matchingValue S (ρ : ℂ) (J.erase i) z‖ ≤
      ‖matchingValue S (ρ : ℂ) J z‖ := by
  have hn := matchingValue_ne_zero_off_focalSegment S hS hsym hrow ρ hρ hz (J.erase i)
  have he := matchingValue_factor_delete S hsym (ρ : ℂ) J i hi z hn
  rw [he, norm_mul]
  have hh := matchingDenominator_norm_ge_focal_distance S hS hsym hrow hρ z J i
  nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (matchingValue S (ρ : ℂ) (J.erase i) z))]

theorem matching_distance_ratio_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (J : Finset ι) (i : ι) (hi : i ∈ J) :
    ‖matchingValue S (ρ : ℂ) (J.erase i) z / matchingValue S (ρ : ℂ) J z‖ ≤
      1 / Metric.infDist z (focalSegment ρ) := by
  have hn := matchingValue_ne_zero_off_focalSegment S hS hsym hrow ρ hρ hz J
  rw [norm_div]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr hn) (focalSegment_infDist_pos hz)).mpr
  simpa only [one_mul, mul_one, mul_comm] using matching_distance_deletion_bound S hS hsym hrow ρ hρ hz J i hi

theorem matching_distance_set_deletion_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (K J : Finset ι) (hK : K ⊆ J) :
    Metric.infDist z (focalSegment ρ) ^ K.card * ‖matchingValue S (ρ : ℂ) (J \ K) z‖ ≤
      ‖matchingValue S (ρ : ℂ) J z‖ :=
  finite_deletion_iterate (fun J => ‖matchingValue S (ρ : ℂ) J z‖)
    (focalSegment_infDist_pos hz).le (matching_distance_deletion_bound S hS hsym hrow ρ hρ hz) K J hK

theorem matching_distance_set_deletion_square_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (K J : Finset ι) (hK : K ⊆ J) :
    Metric.infDist z (focalSegment ρ) ^ (2 * K.card) * ‖matchingValue S (ρ : ℂ) (J \ K) z‖ ^ 2 ≤
      ‖matchingValue S (ρ : ℂ) J z‖ ^ 2 := by
  have h := matching_distance_set_deletion_bound S hS hsym hrow ρ hρ hz K J hK
  have hs := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (focalSegment_infDist_pos hz).le _) (norm_nonneg _)) h 2
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using hs

end EllipticLaw
