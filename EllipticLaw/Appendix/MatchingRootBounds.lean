module

public import EllipticLaw.Appendix.MatchingResolvents

/-!
# Appendix A.1-A.2: matching roots and uniform deletion away from the segment

All roots lie in the real focal segment. For each fixed point off that segment
there is a positive deletion constant uniform over all vertex subsets. The
constant proved here need not equal the sharp distance to the segment; this
uniform positive bound suffices for the pointwise comparison arguments.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem matchingValue_root_in_focalSegment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (J : Finset ι) {z : ℂ}
    (hz : matchingValue S (ρ : ℂ) J z = 0) : z ∈ focalSegment ρ := by
  have him : z.im = 0 := by
    by_contra h
    exact (matchingValue_nonreal S hS hsym ρ hρ z h J).1 hz
  have hnorm : ‖z‖ ≤ 2 * Real.sqrt ρ := by
    by_contra h
    exact (matchingValue_exterior_disk S hS hsym hrow ρ hρ z (lt_of_not_ge h) J).1 hz
  have hreal : (z.re : ℂ) = z := by
    apply Complex.ext
    · rfl
    · exact him.symm
  have habs : |z.re| ≤ 2 * Real.sqrt ρ := by
    rwa [← hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact ⟨him, (abs_le.mp habs).1, (abs_le.mp habs).2⟩

theorem matchingValue_ne_zero_off_focalSegment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ) (J : Finset ι) :
    matchingValue S (ρ : ℂ) J z ≠ 0 :=
  fun h => hz (matchingValue_root_in_focalSegment S hS hsym hrow ρ hρ J h)

omit [LinearOrder ι] [Fintype ι] in
theorem complex_ratio_norm_to_deletion {a b : ℂ} {c : ℝ} (hc : 0 < c) (hb : b ≠ 0)
    (h : ‖a / b‖ ≤ 1 / c) : c * ‖a‖ ≤ ‖b‖ := by
  rw [norm_div] at h
  have hm := (div_le_div_iff₀ (norm_pos_iff.mpr hb) hc).mp h
  simpa only [one_mul, mul_one, mul_comm] using hm

theorem exterior_disk_of_real_off_segment (ρ : ℝ) {z : ℂ} (him : z.im = 0)
    (hz : z ∉ focalSegment ρ) : 2 * Real.sqrt ρ < ‖z‖ := by
  by_contra h
  have hnorm := le_of_not_gt h
  have hreal : (z.re : ℂ) = z := by
    apply Complex.ext
    · rfl
    · exact him.symm
  rw [← hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hz ⟨him, (abs_le.mp hnorm).1, (abs_le.mp hnorm).2⟩

def matchingDeletionScale (ρ : ℝ) (z : ℂ) : ℝ :=
  if z.im = 0 then ‖z‖ - Real.sqrt ρ else |z.im|

theorem matchingDeletionScale_pos (ρ : ℝ) {z : ℂ} (hz : z ∉ focalSegment ρ) :
    0 < matchingDeletionScale ρ z := by
  unfold matchingDeletionScale
  split_ifs with him
  · have hnorm := exterior_disk_of_real_off_segment ρ him hz
    have hb := Real.sqrt_nonneg ρ
    linarith
  · exact abs_pos.mpr him

theorem matching_deletion_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingDeletionScale ρ z * ‖matchingValue S (ρ : ℂ) (J.erase i) z‖ ≤
      ‖matchingValue S (ρ : ℂ) J z‖ := by
  have hc := matchingDeletionScale_pos ρ hz
  by_cases him : z.im = 0
  · have hnorm := exterior_disk_of_real_off_segment ρ him hz
    have h := matchingValue_exterior_disk S hS hsym hrow ρ hρ z hnorm J
    simp only [matchingDeletionScale, him, ite_true] at hc ⊢
    exact complex_ratio_norm_to_deletion hc h.1 (h.2 i hi)
  · have h := matchingValue_nonreal S hS hsym ρ hρ z him J
    simp only [matchingDeletionScale, him, ite_false] at hc ⊢
    exact complex_ratio_norm_to_deletion hc h.1 (h.2 i hi)

/-- A single positive constant controls deletion in every vertex subset.
For nonreal shifts it is `abs (im z)`; for real shifts outside the focal
segment it is `norm z - sqrt rho`. -/
theorem matching_uniform_deletion (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : Finset ι,
      matchingValue S (ρ : ℂ) J z ≠ 0 ∧ ∀ i ∈ J,
        c * ‖matchingValue S (ρ : ℂ) (J.erase i) z‖ ≤ ‖matchingValue S (ρ : ℂ) J z‖ := by
  exact ⟨matchingDeletionScale ρ z, matchingDeletionScale_pos ρ hz, fun J =>
    ⟨matchingValue_ne_zero_off_focalSegment S hS hsym hrow ρ hρ hz J,
      matching_deletion_bound S hS hsym hrow ρ hρ hz J⟩⟩

end EllipticLaw
