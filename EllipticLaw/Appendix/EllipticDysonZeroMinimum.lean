module

public import EllipticLaw.Appendix.EllipticDysonPotentialBound

/-! # Zero-height minimization and the exact ellipse potential -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem dysonRatio_closed_denominators {a r : ℝ} (ha : |a| < 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 < 1+a*r ∧ 0 < 1-a*r := by
  have habs : |a*r| < 1 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg a)).trans_lt (by simpa using ha)
  exact ⟨by linarith [(abs_lt.mp habs).1],by linarith [(abs_lt.mp habs).2]⟩

theorem dysonRatio_strictMonoOn_closed {a : ℝ} (ha : |a| < 1) :
    StrictMonoOn (dysonRatio a) (Set.Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · intro r hr
    exact (hasDerivAt_dysonRatio a r (dysonRatio_closed_denominators ha hr).1.ne').continuousAt.continuousWithinAt
  · intro r hr
    have hden := dysonRatio_closed_denominators ha (interior_subset hr)
    rw [(hasDerivAt_dysonRatio a r hden.1.ne').deriv]
    exact div_pos hden.2 (pow_pos hden.1 3)

theorem ellipticDysonScalar_zero_monotoneOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) : MonotoneOn (ellipticDysonScalar ρ z 0) (Set.Icc (0:ℝ) 1) := by
  have ha : |ρ| < 1 := by simpa [abs_of_nonneg hρ] using hρ1
  intro a haI b hbI hab
  have hx := (dysonRatio_strictMonoOn_closed ha).monotoneOn haI hbI hab
  have hy := (dysonRatio_strictMonoOn_closed (a := -ρ) (by simpa using ha)).monotoneOn haI hbI hab
  simp only [ellipticDysonScalar, zero_pow two_ne_zero, zero_mul, zero_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

theorem ellipticDysonScalar_zero_one (ρ : ℝ) (z : ℂ) :
    ellipticDysonScalar ρ z 0 1 = samplingFraction ρ z := by
  simp [ellipticDysonScalar, dysonRatio, samplingFraction, sub_eq_add_neg, div_eq_mul_inv]

theorem ellipticDysonZeroObjective_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) : ContinuousOn (ellipticDysonZeroObjective ρ z) (Set.Ioc (0:ℝ) 1) := by
  have ha : |ρ| < 1 := by simpa [abs_of_nonneg hρ] using hρ1
  intro r hr
  have hden := dysonRatio_closed_denominators ha ⟨hr.1.le,hr.2⟩
  have hlog : ContinuousAt (fun u : ℝ => Real.log u) r := continuousAt_id.log hr.1.ne'
  have hx : ContinuousAt (fun u : ℝ => z.re^2*u/(1+ρ*u)) r :=
    (continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden.1.ne'
  have hy : ContinuousAt (fun u : ℝ => z.im^2*u/(1-ρ*u)) r :=
    (continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden.2.ne'
  have hc : ContinuousAt (ellipticDysonZeroObjective ρ z) r :=
    (((hlog.neg.add hx).add hy).sub_const 1).div_const 2
  exact hc.continuousWithinAt

theorem hasDerivAt_ellipticDysonZeroObjective {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (ellipticDysonZeroObjective ρ z)
      ((ellipticDysonScalar ρ z 0 r-1)/(2*r)) r := by
  have ha : |ρ| < 1 := by simpa [abs_of_nonneg hρ] using hρ1
  have hden := dysonRatio_closed_denominators ha ⟨hr.1.le,hr.2.le⟩
  have hh := hasDerivAt_ellipticDysonObjective ρ z 0 r hr.1.ne' (sub_pos.mpr hr.2).ne'
    hden.1.ne' hden.2.ne'
  have he : ellipticDysonObjective ρ z 0 = ellipticDysonZeroObjective ρ z := by
    ext u
    simp [ellipticDysonObjective]
  rw [he] at hh
  exact hh

theorem ellipticDysonZeroObjective_minimum {ρ s : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hsF : ellipticDysonScalar ρ z 0 s ≤ 1)
    (hcrit : s < 1 → ellipticDysonScalar ρ z 0 s = 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ellipticDysonZeroObjective ρ z s ≤ ellipticDysonZeroObjective ρ z r := by
  have hmono := ellipticDysonScalar_zero_monotoneOn hρ hρ1 z
  have hcont := ellipticDysonZeroObjective_continuousOn hρ hρ1 z
  have hInt (a b : ℝ) (ha : 0 < a) (hb : b ≤ 1) (u : ℝ)
      (hu : u ∈ interior (Set.Icc a b)) : u ∈ Set.Ioo (0:ℝ) 1 := by
    rw [interior_Icc] at hu
    exact ⟨ha.trans hu.1,hu.2.trans_le hb⟩
  by_cases hle : s ≤ r
  · by_cases heq : s = r
    · rw [heq]
    have hstat : ellipticDysonScalar ρ z 0 s = 1 :=
      hcrit ((lt_of_le_of_ne hle heq).trans_le hr1)
    have hsub : Set.Icc s r ⊆ Set.Ioc (0:ℝ) 1 :=
      fun u hu => ⟨hs0.trans_le hu.1,hu.2.trans hr1⟩
    have hh := monotoneOn_of_deriv_nonneg (convex_Icc s r) (hcont.mono hsub)
      (fun u hu => (hasDerivAt_ellipticDysonZeroObjective hρ hρ1 z
        (hInt s r hs0 hr1 u hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' := hInt s r hs0 hr1 u hu
        rw [(hasDerivAt_ellipticDysonZeroObjective hρ hρ1 z hu').deriv]
        apply div_nonneg _ (by linarith [hu'.1])
        have hh := hmono ⟨hs0.le,hs1⟩ ⟨hu'.1.le,hu'.2.le⟩ (interior_subset hu).1
        rw [hstat] at hh
        linarith)
    exact hh ⟨le_refl s,hle⟩ ⟨hle,le_refl r⟩ hle
  · have hle := le_of_not_ge hle
    have hsub : Set.Icc r s ⊆ Set.Ioc (0:ℝ) 1 :=
      fun u hu => ⟨hr0.trans_le hu.1,hu.2.trans hs1⟩
    have hh := antitoneOn_of_deriv_nonpos (convex_Icc r s) (hcont.mono hsub)
      (fun u hu => (hasDerivAt_ellipticDysonZeroObjective hρ hρ1 z
        (hInt r s hr0 hs1 u hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' := hInt r s hr0 hs1 u hu
        rw [(hasDerivAt_ellipticDysonZeroObjective hρ hρ1 z hu').deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hu'.1])
        have hh := hmono ⟨hu'.1.le,hu'.2.le⟩ ⟨hs0.le,hs1⟩ (interior_subset hu).2
        linarith)
    exact hh ⟨le_refl r,hle⟩ ⟨hle,le_refl s⟩ hle

end EllipticLaw
