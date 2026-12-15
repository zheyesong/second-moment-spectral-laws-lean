module

public import EllipticLaw.Appendix.EllipticDysonZeroMinimum

/-! # Two-sided height error for the actual ellipse potential

The zero-height variational minimum equals the normalized-area ellipse
potential. Hence the scalar Dyson potential lies between that potential and
that potential plus the height, including real points and the boundary.
-/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exterior_branch_scalar_equation {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z g : ℂ) (hg : g ≠ 0) (hq : (ρ:ℂ)*g^2-z*g+1 = 0) (hn : ‖g‖ ≤ 1) :
    ellipticDysonScalar ρ z 0 (Complex.normSq g) = 1 := by
  obtain ⟨hx,hy⟩ := exterior_branch_coordinate_formulas hρ hρ1 z g hg hq hn
  let r := Complex.normSq g
  have hr0 : 0 < r := Complex.normSq_pos.mpr hg
  have hr1 : r ≤ 1 := by change Complex.normSq g ≤ 1; rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg g]
  have hden := dysonRatio_closed_denominators
    (show |ρ| < 1 by simpa [abs_of_nonneg hρ] using hρ1) ⟨hr0.le,hr1⟩
  change g.re = r*z.re/(1+ρ*r) at hx
  change g.im = -r*z.im/(1-ρ*r) at hy
  have hnorm : g.re^2+g.im^2 = r := by
    dsimp only [r]
    simp [Complex.normSq_apply, pow_two]
  have he : ellipticDysonScalar ρ z 0 r = (g.re^2+g.im^2)/r := by
    rw [hx,hy]
    dsimp only [ellipticDysonScalar, dysonRatio]
    simp only [zero_pow two_ne_zero, zero_mul, zero_add, neg_mul, ← sub_eq_add_neg]
    field_simp [hr0.ne',hden.1.ne',hden.2.ne']
    <;> ring
  rw [he,hnorm,div_self hr0.ne']

theorem exists_ellipse_optimal_zeroHeight_trial {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ellipticDysonZeroObjective ρ z s = horizontalEllipticPotential ρ z ∧
      ellipticDysonScalar ρ z 0 s ≤ 1 ∧
      (s < 1 → ellipticDysonScalar ρ z 0 s = 1) := by
  by_cases hin : samplingFraction ρ z < 1
  · refine ⟨1,zero_lt_one,le_refl 1,?_,?_,?_⟩
    · rw [ellipticDysonZeroObjective_one, horizontalEllipticPotential_interior_formula hρ hρ1 hin]
    · rw [ellipticDysonScalar_zero_one]
      exact hin.le
    · intro h
      exact (lt_irrefl 1 h).elim
  · have hout : 1 ≤ samplingFraction ρ z := le_of_not_gt hin
    have hz : z ∉ focalSegment ρ := fun h => hin (focalSegment_subset_ellipse hρ hρ1 h)
    obtain ⟨g,hg,hq,hbranch⟩ := exists_semicircle_exterior_branch hρ z hz
    have hn := exterior_branch_norm_le_one hρ hρ1 z g hg hq hbranch hout
    have hF := exterior_branch_scalar_equation hρ hρ1 z g hg hq hn
    refine ⟨Complex.normSq g,Complex.normSq_pos.mpr hg,?_,?_,hF.le,fun _ => hF⟩
    · rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg g]
    · rw [ellipticDysonZeroObjective_exterior ρ hρ hρ1 z g hg hq hn,
        horizontalEllipticPotential_exterior_formula hρ hρ1 hout,
        semicirclePotential_exterior_formula hρ z g hg hq hbranch]

theorem ellipticDysonZeroObjective_lower {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    horizontalEllipticPotential ρ z ≤ ellipticDysonZeroObjective ρ z r := by
  obtain ⟨s,hs0,hs1,hU,hF,hcrit⟩ := exists_ellipse_optimal_zeroHeight_trial hρ hρ1 z
  rw [← hU]
  exact ellipticDysonZeroObjective_minimum hρ hρ1 z hs0 hs1 hF hcrit r hr0 hr1

theorem ellipticDysonPotential_lower {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    horizontalEllipticPotential ρ z ≤ ellipticDysonPotential ρ z η := by
  have hr := ellipticDysonParameter_spec hρ hρ1 hη z
  have hh := ellipticDysonZeroObjective_lower hρ hρ1 z hr.1.1 hr.1.2.le
  have hc : 0 ≤ η^2*ellipticDysonParameter ρ z η/(2*(1-ellipticDysonParameter ρ z η)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hr.1.1.le) (by linarith [hr.1.2])
  unfold ellipticDysonPotential ellipticDysonObjective
  linarith

theorem ellipticDysonPotential_height_error {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    0 ≤ ellipticDysonPotential ρ z η-horizontalEllipticPotential ρ z ∧
      ellipticDysonPotential ρ z η-horizontalEllipticPotential ρ z ≤ η := by
  exact ⟨sub_nonneg.mpr (ellipticDysonPotential_lower hρ hρ1 hη z),
    by linarith [ellipticDysonPotential_upper hρ hρ1 hη z]⟩

theorem ellipticDysonPotential_zero_height {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => ellipticDysonPotential ρ z (η n)) atTop
      (nhds (horizontalEllipticPotential ρ z)) := by
  have hh := squeeze_zero (fun n => (ellipticDysonPotential_height_error hρ hρ1 (hη n) z).1)
    (fun n => (ellipticDysonPotential_height_error hρ hρ1 (hη n) z).2) hlim
  have hs := hh.add_const (horizontalEllipticPotential ρ z)
  simpa only [sub_add_cancel,zero_add] using hs

end EllipticLaw
