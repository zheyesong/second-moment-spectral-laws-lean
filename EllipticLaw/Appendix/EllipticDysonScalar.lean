module

public import EllipticLaw.Basic

/-! # Scalar reduction of the elliptic Hermitized Dyson equation

The positive-height equation has a unique parameter in `(0,1)`. This is a
deterministic part of the Gaussian potential identification in Lemma 3.3.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def dysonRatio (a r : ℝ) : ℝ := r/(1+a*r)^2

def ellipticDysonScalar (ρ : ℝ) (z : ℂ) (η r : ℝ) : ℝ :=
  η^2*dysonRatio (-1) r + z.re^2*dysonRatio ρ r + z.im^2*dysonRatio (-ρ) r

theorem dysonRatio_denominator_pos {a r : ℝ} (ha : |a| ≤ 1)
    (hr : r ∈ Set.Ico (0:ℝ) 1) : 0 < 1+a*r := by
  have hlow : -1 ≤ a := (abs_le.mp ha).1
  have hh := mul_le_mul_of_nonneg_right hlow hr.1
  linarith [hr.2]

theorem dysonRatio_numerator_pos {a r : ℝ} (ha : |a| ≤ 1)
    (hr : r ∈ Set.Ico (0:ℝ) 1) : 0 < 1-a*r := by
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hr.1
  linarith [hr.2]

theorem hasDerivAt_dysonRatio (a r : ℝ) (h : 1+a*r ≠ 0) :
    HasDerivAt (dysonRatio a) ((1-a*r)/(1+a*r)^3) r := by
  have hh := (hasDerivAt_id r).div
    (((hasDerivAt_id r).const_mul a).const_add 1 |>.pow 2) (pow_ne_zero 2 h)
  convert hh using 1
  · rfl
  · dsimp
    field_simp
    <;> ring

theorem dysonRatio_strictMonoOn {a : ℝ} (ha : |a| ≤ 1) :
    StrictMonoOn (dysonRatio a) (Set.Ico (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
  · intro r hr
    exact (hasDerivAt_dysonRatio a r (dysonRatio_denominator_pos ha hr).ne').continuousAt.continuousWithinAt
  · intro r hr
    have hm := interior_subset hr
    rw [(hasDerivAt_dysonRatio a r (dysonRatio_denominator_pos ha hm).ne').deriv]
    exact div_pos (dysonRatio_numerator_pos ha hm) (pow_pos (dysonRatio_denominator_pos ha hm) 3)

theorem dysonRatio_nonneg {a r : ℝ} (hr : 0 ≤ r) : 0 ≤ dysonRatio a r :=
  div_nonneg hr (sq_nonneg _)

theorem ellipticDysonScalar_strictMonoOn {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    StrictMonoOn (ellipticDysonScalar ρ z η) (Set.Ico (0:ℝ) 1) := by
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  intro a haI b hbI hab
  have h0 := dysonRatio_strictMonoOn (a := -1) (by norm_num) haI hbI hab
  have h1 := (dysonRatio_strictMonoOn ha).monotoneOn haI hbI hab.le
  have h2 := (dysonRatio_strictMonoOn (a := -ρ) (by simpa using ha)).monotoneOn haI hbI hab.le
  unfold ellipticDysonScalar
  exact add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h0 (sq_pos_of_pos hη))
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

theorem ellipticDysonScalar_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (η : ℝ) : ContinuousOn (ellipticDysonScalar ρ z η) (Set.Ico (0:ℝ) 1) := by
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  have hratio (a : ℝ) (hh : |a| ≤ 1) : ContinuousOn (dysonRatio a) (Set.Ico (0:ℝ) 1) := by
    intro r hr
    exact (hasDerivAt_dysonRatio a r (dysonRatio_denominator_pos hh hr).ne').continuousAt.continuousWithinAt
  exact ((hratio (-1) (by norm_num)).const_mul _ |>.add ((hratio ρ ha).const_mul _)).add
    ((hratio (-ρ) (by simpa using ha)).const_mul _)

theorem ellipticDysonScalar_exists_unique {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    ∃! r : ℝ, r ∈ Set.Ioo (0:ℝ) 1 ∧ ellipticDysonScalar ρ z η r = 1 := by
  let b := (1+η)⁻¹
  have hden : 0 < 1+η := by linarith
  have hb0 : 0 < b := inv_pos.mpr hden
  have hb1 : b < 1 := by dsimp [b]; exact (inv_lt_one₀ hden).mpr (by linarith)
  have hb : b ∈ Set.Ico (0:ℝ) 1 := ⟨hb0.le,hb1⟩
  have hfirst : η^2*dysonRatio (-1) b = 1+η := by
    dsimp [dysonRatio, b]
    field_simp [hη.ne']
    <;> ring
  have hhigh : 1 < ellipticDysonScalar ρ z η b := by
    unfold ellipticDysonScalar
    rw [hfirst]
    linarith [mul_nonneg (sq_nonneg z.re) (dysonRatio_nonneg (a := ρ) hb0.le),
      mul_nonneg (sq_nonneg z.im) (dysonRatio_nonneg (a := -ρ) hb0.le)]
  have hzero : ellipticDysonScalar ρ z η 0 = 0 := by simp [ellipticDysonScalar, dysonRatio]
  have hc := (ellipticDysonScalar_continuousOn hρ hρ1 z η).mono
    (show Set.Icc 0 b ⊆ Set.Ico (0:ℝ) 1 from fun r hr => ⟨hr.1,hr.2.trans_lt hb1⟩)
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc hb0.le hc
    (show (1:ℝ) ∈ Set.Icc (ellipticDysonScalar ρ z η 0) (ellipticDysonScalar ρ z η b) by
      rw [hzero]; exact ⟨zero_le_one,hhigh.le⟩)
  have hr0 : 0 < r := by
    by_contra hn
    have he : r = 0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [he,hzero] at heq
    norm_num at heq
  have hr1 : r < 1 := hr.2.trans_lt hb1
  refine ⟨r,⟨⟨hr0,hr1⟩,heq⟩,?_⟩
  intro s hs
  exact (ellipticDysonScalar_strictMonoOn hρ hρ1 hη z).injOn
    ⟨hs.1.1.le,hs.1.2⟩ ⟨hr0.le,hr1⟩ (hs.2.trans heq.symm)

end EllipticLaw
