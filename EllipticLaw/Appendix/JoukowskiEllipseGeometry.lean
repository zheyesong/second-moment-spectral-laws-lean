module

public import EllipticLaw.Appendix.EllipseStretch

/-! # The exterior Joukowski root detects membership in the ellipse -/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem samplingFraction_Joukowski_factor {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u : ℂ} (hu : u ≠ 0) :
    samplingFraction ρ (u+(ρ:ℂ)/u)-1 =
      ((Complex.normSq u-1)*(Complex.normSq u-ρ^2)/(Complex.normSq u)^2)*samplingFraction ρ u := by
  have hp : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
  have hA : 1+ρ ≠ 0 := by linarith
  have hB : 1-ρ ≠ 0 := by linarith
  have hRe : (u+(ρ:ℂ)/u).re = (1+ρ/Complex.normSq u)*u.re := by
    simp only [Complex.add_re,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
  have hIm : (u+(ρ:ℂ)/u).im = (1-ρ/Complex.normSq u)*u.im := by
    simp only [Complex.add_im,Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_sub]
    ring
  unfold samplingFraction
  rw [hRe,hIm]
  field_simp
  simp only [Complex.normSq_apply]
  ring

theorem samplingFraction_Joukowski_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u : ℂ} (hLarge : Real.sqrt ρ < ‖u‖) :
    samplingFraction ρ (u+(ρ:ℂ)/u) ≤ 1 ↔ ‖u‖ ≤ 1 := by
  have hup : 0 < ‖u‖ := (Real.sqrt_nonneg ρ).trans_lt hLarge
  have hu : u ≠ 0 := norm_pos_iff.mp hup
  have hP : ρ^2 < Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq]
    have hs := pow_lt_pow_left₀ hLarge (Real.sqrt_nonneg ρ) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt hρ] at hs
    nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ1.le)]
  have hN : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hF : 0 < (Complex.normSq u-ρ^2)/(Complex.normSq u)^2*samplingFraction ρ u := by
    apply mul_pos
    · exact div_pos (sub_pos.mpr hP) (sq_pos_of_pos hN)
    · exact samplingFraction_pos hρ hρ1 hu
  have hEq := samplingFraction_Joukowski_factor hρ hρ1 hu
  have hEq' : samplingFraction ρ (u+(ρ:ℂ)/u)-1 = (Complex.normSq u-1)*
      ((Complex.normSq u-ρ^2)/(Complex.normSq u)^2*samplingFraction ρ u) := by
    rw [hEq]
    ring
  have hNorm : Complex.normSq u ≤ 1 ↔ ‖u‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg u]
  rw [← hNorm]
  constructor
  · intro hz
    by_contra h
    have hp : 0 < Complex.normSq u-1 := by linarith
    have hh := mul_pos hp hF
    linarith
  · intro hp
    have hh := mul_nonpos_of_nonpos_of_nonneg (by linarith : Complex.normSq u-1 ≤ 0) hF.le
    linarith

theorem samplingFraction_Joukowski_lt_one {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u : ℂ} (hLarge : Real.sqrt ρ < ‖u‖) :
    samplingFraction ρ (u+(ρ:ℂ)/u) < 1 ↔ ‖u‖ < 1 := by
  have hup : 0 < ‖u‖ := (Real.sqrt_nonneg ρ).trans_lt hLarge
  have hu : u ≠ 0 := norm_pos_iff.mp hup
  have hP : ρ^2 < Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq]
    have hs := pow_lt_pow_left₀ hLarge (Real.sqrt_nonneg ρ) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt hρ] at hs
    nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ1.le)]
  have hN : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hF : 0 < (Complex.normSq u-ρ^2)/(Complex.normSq u)^2*samplingFraction ρ u :=
    mul_pos (div_pos (sub_pos.mpr hP) (sq_pos_of_pos hN)) (samplingFraction_pos hρ hρ1 hu)
  have hEq : samplingFraction ρ (u+(ρ:ℂ)/u)-1 = (Complex.normSq u-1)*
      ((Complex.normSq u-ρ^2)/(Complex.normSq u)^2*samplingFraction ρ u) := by
    rw [samplingFraction_Joukowski_factor hρ hρ1 hu]
    ring
  constructor
  · intro hz
    have hp : Complex.normSq u < 1 := by
      by_contra h
      have hh := mul_nonneg (by linarith : 0 ≤ Complex.normSq u-1) hF.le
      linarith
    rw [Complex.normSq_eq_norm_sq] at hp
    nlinarith
  · intro hn
    have hp : Complex.normSq u-1 < 0 := by rw [Complex.normSq_eq_norm_sq]; nlinarith
    have hh := mul_neg_of_neg_of_pos hp hF
    linarith

end EllipticLaw
