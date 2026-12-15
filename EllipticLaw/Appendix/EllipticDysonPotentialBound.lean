module

public import EllipticLaw.Appendix.EllipticDysonObjective
public import EllipticLaw.Appendix.EllipticPotentialFormula
public import EllipticLaw.Appendix.SemicircleQuadraticBranch

/-! # The Dyson variational potential is at most the ellipse potential plus height -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipticDysonZeroObjective_one (ρ : ℝ) (z : ℂ) :
    ellipticDysonZeroObjective ρ z 1 = interiorPotential ρ z := by
  simp only [ellipticDysonZeroObjective, Real.log_one, neg_zero, mul_one, zero_add,
    interiorPotential]

theorem exterior_branch_norm_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z g : ℂ) (hg : g ≠ 0) (hq : (ρ:ℂ)*g^2-z*g+1 = 0)
    (hbranch : Real.sqrt ρ*‖g‖ < 1) (hout : 1 ≤ samplingFraction ρ z) : ‖g‖ ≤ 1 := by
  have hh := (elliptic_circle_outside_iff hρ hρ1 (r := 1) zero_lt_one z g hg
    (by simpa using hq) (by simpa using hbranch)).mpr (by simpa using hout)
  simpa using hh

theorem exterior_branch_coordinate_formulas {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z g : ℂ) (hg : g ≠ 0) (hq : (ρ:ℂ)*g^2-z*g+1 = 0)
    (hn : ‖g‖ ≤ 1) :
    g.re = Complex.normSq g*z.re/(1+ρ*Complex.normSq g) ∧
      g.im = -Complex.normSq g*z.im/(1-ρ*Complex.normSq g) := by
  let r := Complex.normSq g
  have hr0 : 0 < r := Complex.normSq_pos.mpr hg
  have hr1 : r ≤ 1 := by change Complex.normSq g ≤ 1; rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg g]
  have hp : 1+ρ*r ≠ 0 := (show 0 < 1+ρ*r by nlinarith [mul_nonneg hρ hr0.le]).ne'
  have hm : 1-ρ*r ≠ 0 := (show 0 < 1-ρ*r by nlinarith [mul_le_mul_of_nonneg_left hr1 hρ]).ne'
  have hz : z = g⁻¹+(ρ:ℂ)*g := by
    apply (mul_left_inj' hg).mp
    rw [add_mul, inv_mul_cancel₀ hg, mul_assoc, ← pow_two]
    linear_combination -hq
  have hx := congrArg Complex.re hz
  have hy := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.inv_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hx
  simp only [Complex.add_im, Complex.inv_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at hy
  constructor
  · apply (eq_div_iff hp).mpr
    change g.re*(1+ρ*r) = r*z.re
    have hh := (div_eq_iff hr0.ne').mp (show g.re/r = z.re-ρ*g.re by linarith [hx])
    nlinarith
  · apply (eq_div_iff hm).mpr
    change g.im*(1-ρ*r) = -r*z.im
    have hh := (div_eq_iff hr0.ne').mp (show -g.im/r = z.im-ρ*g.im by linarith [hy])
    nlinarith

theorem ellipticDysonZeroObjective_exterior (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z g : ℂ) (hg : g ≠ 0) (hq : (ρ:ℂ)*g^2-z*g+1 = 0) (hn : ‖g‖ ≤ 1) :
    ellipticDysonZeroObjective ρ z (Complex.normSq g) = exteriorSemicircleFormula ρ g := by
  obtain ⟨hx,hy⟩ := exterior_branch_coordinate_formulas hρ hρ1 z g hg hq hn
  have hcoord : z.re^2*Complex.normSq g/(1+ρ*Complex.normSq g)+
      z.im^2*Complex.normSq g/(1-ρ*Complex.normSq g) = (z*g).re := by
    simp only [Complex.mul_re]
    rw [hx,hy]
    ring
  have hRe : (z*g).re = 1+ρ*(g^2).re := by
    have hh := congrArg Complex.re hq
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at hh
    rw [Complex.mul_re]
    linarith
  have hlog : Real.log (Complex.normSq g) = 2*Real.log ‖g‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    norm_num
  unfold ellipticDysonZeroObjective exteriorSemicircleFormula
  rw [hlog]
  linarith [hcoord,hRe]

theorem exists_ellipse_zeroHeight_trial {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ellipticDysonZeroObjective ρ z s = horizontalEllipticPotential ρ z := by
  by_cases hin : samplingFraction ρ z < 1
  · refine ⟨1,zero_lt_one,le_refl 1,?_⟩
    rw [ellipticDysonZeroObjective_one, horizontalEllipticPotential_interior_formula hρ hρ1 hin]
  · have hout : 1 ≤ samplingFraction ρ z := le_of_not_gt hin
    have hz : z ∉ focalSegment ρ := by
      intro hz
      exact hin (focalSegment_subset_ellipse hρ hρ1 hz)
    obtain ⟨g,hg,hq,hbranch⟩ := exists_semicircle_exterior_branch hρ z hz
    have hn := exterior_branch_norm_le_one hρ hρ1 z g hg hq hbranch hout
    refine ⟨Complex.normSq g,Complex.normSq_pos.mpr hg,?_,?_⟩
    · rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg g]
    · rw [ellipticDysonZeroObjective_exterior ρ hρ hρ1 z g hg hq hn,
        horizontalEllipticPotential_exterior_formula hρ hρ1 hout,
        semicirclePotential_exterior_formula hρ z g hg hq hbranch]

theorem ellipticDysonPotential_upper {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    ellipticDysonPotential ρ z η ≤ horizontalEllipticPotential ρ z+η := by
  obtain ⟨s,hs0,hs1,hs⟩ := exists_ellipse_zeroHeight_trial hρ hρ1 z
  rw [← hs]
  exact ellipticDysonPotential_le_trial_height hρ hρ1 hη z hs0 hs1

end EllipticLaw
