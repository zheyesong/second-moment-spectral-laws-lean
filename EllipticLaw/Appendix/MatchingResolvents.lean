module

public import EllipticLaw.Appendix.MatchingValues
public import EllipticLaw.Appendix.ComplexResolventBounds

/-!
# Appendix A.1-A.2: finite matching resolvent bounds

The deletion recurrence preserves the upper half-plane and a uniform inverse
bound there. A second induction controls the exterior of the root disk.
Together they give root confinement and uniform deletion estimates without
introducing a path-tree representation as an assumption.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

theorem matchingValue_upper_half_plane (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (ρ : ℝ) (hρ : 0 ≤ ρ) (z : ℂ) (hz : 0 < z.im)
    (J : Finset ι) :
    matchingValue S (ρ : ℂ) J z ≠ 0 ∧ ∀ i ∈ J,
      (matchingValue S (ρ : ℂ) (J.erase i) z / matchingValue S (ρ : ℂ) J z).im ≤ 0 ∧
      ‖matchingValue S (ρ : ℂ) (J.erase i) z / matchingValue S (ρ : ℂ) J z‖ ≤ 1 / z.im := by
  classical
  refine Finset.strongInductionOn J ?_
  intro J ih
  have hden (i : ι) (hi : i ∈ J) : z.im ≤ (matchingDenominator S (ρ : ℂ) J i z).im := by
    have hk := ih (J.erase i) (Finset.erase_ssubset hi)
    exact weighted_denominator_im (J.erase i) (fun j => S i j)
      (fun j => matchingValue S (ρ : ℂ) ((J.erase i).erase j) z /
        matchingValue S (ρ : ℂ) (J.erase i) z)
      (fun j _ => hS i j) (fun j hj => (hk.2 j hj).1) hρ z
  have hn : matchingValue S (ρ : ℂ) J z ≠ 0 := by
    by_cases hJ : J = ∅
    · subst J
      simp
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      have hk := ih (J.erase i) (Finset.erase_ssubset hi)
      have hd : matchingDenominator S (ρ : ℂ) J i z ≠ 0 := by
        intro hzero
        have him : (matchingDenominator S (ρ : ℂ) J i z).im = 0 := congrArg Complex.im hzero
        have hpos := hz.trans_le (hden i hi)
        linarith
      rw [matchingValue_factor_delete S hsym (ρ : ℂ) J i hi z hk.1]
      exact mul_ne_zero hk.1 hd
  refine ⟨hn, ?_⟩
  intro i hi
  have hk := ih (J.erase i) (Finset.erase_ssubset hi)
  rw [matchingRatio_eq_inverse_denominator S hsym (ρ : ℂ) J i hi z hk.1]
  exact ⟨inverse_im_nonpos_of_im_nonneg (hz.le.trans (hden i hi)),
    inverse_norm_le_of_im_le hz (hden i hi)⟩

theorem matchingValue_nonreal (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (ρ : ℝ) (hρ : 0 ≤ ρ) (z : ℂ) (hz : z.im ≠ 0)
    (J : Finset ι) :
    matchingValue S (ρ : ℂ) J z ≠ 0 ∧ ∀ i ∈ J,
      ‖matchingValue S (ρ : ℂ) (J.erase i) z / matchingValue S (ρ : ℂ) J z‖ ≤ 1 / |z.im| := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hconj : 0 < (conj z).im := by simpa only [Complex.conj_im] using neg_pos.mpr hneg
    have hu := matchingValue_upper_half_plane S hS hsym ρ hρ (conj z) hconj J
    refine ⟨?_, ?_⟩
    · intro hzero
      apply hu.1
      rw [matchingValue_conj_real S ρ J z, hzero, map_zero]
    · intro i hi
      have h := (hu.2 i hi).2
      rw [matchingValue_conj_real S ρ (J.erase i) z, matchingValue_conj_real S ρ J z,
        ← map_div₀, Complex.norm_conj] at h
      simpa only [Complex.conj_im, abs_of_neg hneg] using h
  · have hu := matchingValue_upper_half_plane S hS hsym ρ hρ z hpos J
    exact ⟨hu.1, fun i hi => by simpa only [abs_of_pos hpos] using (hu.2 i hi).2⟩

variable [Fintype ι]

omit [LinearOrder ι] in
theorem profile_subsum_le_one (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i, ∑ j, S i j ≤ 1) (i : ι) (J : Finset ι) : ∑ j ∈ J, S i j ≤ 1 := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun j _ _ => hS i j)).trans
  exact hrow i

theorem matchingValue_exterior_disk (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (z : ℂ) (hz : 2 * Real.sqrt ρ < ‖z‖) (J : Finset ι) :
    matchingValue S (ρ : ℂ) J z ≠ 0 ∧ ∀ i ∈ J,
      ‖matchingValue S (ρ : ℂ) (J.erase i) z / matchingValue S (ρ : ℂ) J z‖ ≤
        1 / (‖z‖ - Real.sqrt ρ) := by
  classical
  have hc : 0 < ‖z‖ - Real.sqrt ρ := by have hb := Real.sqrt_nonneg ρ; linarith
  refine Finset.strongInductionOn J ?_
  intro J ih
  have hden (i : ι) (hi : i ∈ J) :
      ‖z‖ - Real.sqrt ρ ≤ ‖matchingDenominator S (ρ : ℂ) J i z‖ := by
    have hk := ih (J.erase i) (Finset.erase_ssubset hi)
    exact weighted_denominator_norm (J.erase i) (fun j => S i j)
      (fun j => matchingValue S (ρ : ℂ) ((J.erase i).erase j) z /
        matchingValue S (ρ : ℂ) (J.erase i) z)
      (fun j _ => hS i j) (profile_subsum_le_one S hS hrow i (J.erase i)) hρ z hz hk.2
  have hn : matchingValue S (ρ : ℂ) J z ≠ 0 := by
    by_cases hJ : J = ∅
    · subst J
      simp
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      have hk := ih (J.erase i) (Finset.erase_ssubset hi)
      have hd : matchingDenominator S (ρ : ℂ) J i z ≠ 0 :=
        norm_pos_iff.mp (hc.trans_le (hden i hi))
      rw [matchingValue_factor_delete S hsym (ρ : ℂ) J i hi z hk.1]
      exact mul_ne_zero hk.1 hd
  refine ⟨hn, ?_⟩
  intro i hi
  have hk := ih (J.erase i) (Finset.erase_ssubset hi)
  rw [matchingRatio_eq_inverse_denominator S hsym (ρ : ℂ) J i hi z hk.1]
  exact inverse_norm_le_of_pos_le_norm hc (hden i hi)

end EllipticLaw
