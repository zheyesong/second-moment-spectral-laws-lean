module

public import EllipticLaw.Appendix.SemicirclePotentialFormula

/-! # Existence of the exterior quadratic branch off the focal segment -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exists_Joukowski_pair (b : ℝ) (z : ℂ) :
    ∃ u v : ℂ, u + v = z ∧ u * v = (b : ℂ) := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4 * (b : ℂ)) (by norm_num : 0 < (2 : ℕ))
  refine ⟨(z + d) / 2, (z - d) / 2, ?_, ?_⟩
  · ring
  · linear_combination -hd / 4

theorem Joukowski_radius_equality_mem_focal {b : ℝ} (hb : 0 < b) {z u v : ℂ}
    (hs : u + v = z) (hp : u * v = (b : ℂ)) (hu : ‖u‖ = Real.sqrt b) :
    z ∈ focalSegment b := by
  have hnu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact (Real.sqrt_pos.mpr hb).ne')
  have hc : u * conj u = (b : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, Real.sq_sqrt hb.le]
  have hv : v = conj u := mul_left_cancel₀ hnu (hp.trans hc.symm)
  rw [← hs, hv]
  have ha := Complex.abs_re_le_norm u
  rw [hu, abs_le] at ha
  change (u + conj u).im = 0 ∧ -(2 * Real.sqrt b) ≤ (u + conj u).re ∧
    (u + conj u).re ≤ 2 * Real.sqrt b
  simp only [Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.add_re, Complex.conj_re,
    true_and]
  constructor <;> linarith [ha.1, ha.2]

theorem exists_Joukowski_large_root {b : ℝ} (hb : 0 < b) (z : ℂ)
    (hz : z ∉ focalSegment b) :
    ∃ u v : ℂ, u + v = z ∧ u * v = (b : ℂ) ∧ Real.sqrt b < ‖u‖ := by
  obtain ⟨u, v, hs, hp⟩ := exists_Joukowski_pair b z
  have hn : ‖u‖ * ‖v‖ = b := by
    have hh := congrArg norm hp
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] using! hh
  have hlarge : Real.sqrt b ≤ ‖u‖ ∨ Real.sqrt b ≤ ‖v‖ := by
    by_contra hnot
    push Not at hnot
    have hvpos : 0 < ‖v‖ := by nlinarith [norm_nonneg u, norm_nonneg v]
    have hh : ‖u‖ * ‖v‖ < Real.sqrt b * Real.sqrt b :=
      mul_lt_mul hnot.1 hnot.2.le hvpos (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt hb.le]
  rcases hlarge with hu | hv
  · refine ⟨u, v, hs, hp, lt_of_le_of_ne hu ?_⟩
    intro he
    exact hz (Joukowski_radius_equality_mem_focal hb hs hp he.symm)
  · refine ⟨v, u, (add_comm v u).trans hs, (mul_comm v u).trans hp, lt_of_le_of_ne hv ?_⟩
    intro he
    exact hz (Joukowski_radius_equality_mem_focal hb ((add_comm v u).trans hs)
      ((mul_comm v u).trans hp) he.symm)

theorem exists_semicircle_exterior_branch {b : ℝ} (hb : 0 ≤ b) (z : ℂ)
    (hz : z ∉ focalSegment b) :
    ∃ g : ℂ, g ≠ 0 ∧ (b : ℂ) * g ^ 2 - z * g + 1 = 0 ∧ Real.sqrt b * ‖g‖ < 1 := by
  by_cases hb0 : b = 0
  · subst b
    have hz0 : z ≠ 0 := by
      intro he
      apply hz
      simp [he, focalSegment]
    refine ⟨z⁻¹, inv_ne_zero hz0, ?_, ?_⟩
    · simp [hz0]
    · simp
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    obtain ⟨u, v, hs, hp, hu⟩ := exists_Joukowski_large_root hbpos z hz
    have hnu : u ≠ 0 := norm_pos_iff.mp ((Real.sqrt_pos.mpr hbpos).trans hu)
    refine ⟨u⁻¹, inv_ne_zero hnu, ?_, ?_⟩
    · rw [← hs, ← hp]
      field_simp
      ring
    · rw [norm_inv, ← div_eq_mul_inv]
      exact (div_lt_one (norm_pos_iff.mpr hnu)).mpr hu

theorem semicirclePotential_off_focal_formula {b : ℝ} (hb : 0 ≤ b) (z : ℂ)
    (hz : z ∉ focalSegment b) :
    ∃ g : ℂ, g ≠ 0 ∧ (b : ℂ) * g ^ 2 - z * g + 1 = 0 ∧
      Real.sqrt b * ‖g‖ < 1 ∧ semicirclePotential b z = exteriorSemicircleFormula b g := by
  obtain ⟨g, hg, hq, hb'⟩ := exists_semicircle_exterior_branch hb z hz
  exact ⟨g, hg, hq, hb', semicirclePotential_exterior_formula hb z g hg hq hb'⟩

end EllipticLaw
