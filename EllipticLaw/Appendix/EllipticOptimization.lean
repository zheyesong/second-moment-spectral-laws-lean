module

public import EllipticLaw.Basic

/-!
# Appendix A.2: algebra of the optimal sampling fraction

The explicit exterior semicircle formula is evaluated at the optimal transform.
This file proves the algebraic identity; identifying the formula with the
integral semicircle potential is a separate analytic result.
-/

@[expose] public section

noncomputable section
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def ellipseCoordinate (ρ : ℝ) (z : ℂ) : ℂ := ⟨z.re / (1 + ρ), z.im / (1 - ρ)⟩

def optimalSemicircleTransform (ρ : ℝ) (z : ℂ) : ℂ :=
  conj (ellipseCoordinate ρ z) / (samplingFraction ρ z : ℂ)

def exteriorSemicircleFormula (a : ℝ) (g : ℂ) : ℝ :=
  -Real.log ‖g‖ + a / 2 * (g ^ 2).re

theorem ellipseCoordinate_normSq (ρ : ℝ) (z : ℂ) :
    Complex.normSq (ellipseCoordinate ρ z) = samplingFraction ρ z := by
  simp only [ellipseCoordinate, Complex.normSq_apply, samplingFraction]
  rw [← div_pow, ← div_pow]
  ring

theorem ellipseCoordinate_reconstruction {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (z : ℂ) :
    ellipseCoordinate ρ z + (ρ : ℂ) * conj (ellipseCoordinate ρ z) = z := by
  have hp : 1 + ρ ≠ 0 := by linarith
  have hm : 1 - ρ ≠ 0 := by linarith
  apply Complex.ext <;> simp [ellipseCoordinate, Complex.mul_re, Complex.mul_im]
  · field_simp
  · field_simp
    ring

theorem optimalSemicircleTransform_scale {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    (samplingFraction ρ z : ℂ) * optimalSemicircleTransform ρ z = conj (ellipseCoordinate ρ z) := by
  have hlam := (samplingFraction_pos hρ₀ hρ₁ hz).ne'
  have hc : (samplingFraction ρ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  unfold optimalSemicircleTransform
  field_simp [hc]

theorem optimalSemicircleTransform_quadratic {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    ((ρ * samplingFraction ρ z : ℝ) : ℂ) * optimalSemicircleTransform ρ z ^ 2 -
      z * optimalSemicircleTransform ρ z + 1 = 0 := by
  let w := ellipseCoordinate ρ z
  let lam := samplingFraction ρ z
  have hlam : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (samplingFraction_pos hρ₀ hρ₁ hz).ne'
  have hw : w * conj w = (lam : ℂ) := by
    rw [Complex.mul_conj, ellipseCoordinate_normSq]
  have hzrep := ellipseCoordinate_reconstruction hρ₀ hρ₁ z
  change w + (ρ : ℂ) * conj w = z at hzrep
  unfold optimalSemicircleTransform
  rw [Complex.ofReal_mul]
  change (ρ : ℂ) * (lam : ℂ) * (conj w / (lam : ℂ)) ^ 2 - z * (conj w / (lam : ℂ)) + 1 = 0
  rw [← hzrep]
  field_simp
  linear_combination -hw

theorem optimalSemicircleTransform_norm_identity {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    samplingFraction ρ z * ‖optimalSemicircleTransform ρ z‖ ^ 2 = 1 := by
  have hlam := samplingFraction_pos hρ₀ hρ₁ hz
  have hw := Complex.normSq_eq_norm_sq (ellipseCoordinate ρ z)
  rw [ellipseCoordinate_normSq] at hw
  unfold optimalSemicircleTransform
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
  field_simp
  nlinarith

theorem optimalSemicircleTransform_log_identity {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    2 * Real.log ‖optimalSemicircleTransform ρ z‖ = -Real.log (samplingFraction ρ z) := by
  have hlam := samplingFraction_pos hρ₀ hρ₁ hz
  have hn := optimalSemicircleTransform_norm_identity hρ₀ hρ₁ hz
  have hg : ‖optimalSemicircleTransform ρ z‖ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide), mul_zero] at hn
    norm_num at hn
  have hlog := congrArg Real.log hn
  rw [Real.log_mul hlam.ne' (pow_ne_zero _ hg), Real.log_pow, Real.log_one] at hlog
  norm_num at hlog
  linarith

theorem optimalSemicircleTransform_exterior_branch {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    Real.sqrt (ρ * samplingFraction ρ z) * ‖optimalSemicircleTransform ρ z‖ < 1 := by
  have hn := optimalSemicircleTransform_norm_identity hρ₀ hρ₁ hz
  have hlam := samplingFraction_pos hρ₀ hρ₁ hz
  have hs : (Real.sqrt (ρ * samplingFraction ρ z) * ‖optimalSemicircleTransform ρ z‖) ^ 2 = ρ := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ₀ hlam.le)]
    nlinarith
  have hnonneg := mul_nonneg (Real.sqrt_nonneg (ρ * samplingFraction ρ z))
    (norm_nonneg (optimalSemicircleTransform ρ z))
  nlinarith

theorem optimalSemicircleTransform_real_square {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    samplingFraction ρ z ^ 2 * (optimalSemicircleTransform ρ z ^ 2).re =
      (z.re / (1 + ρ)) ^ 2 - (z.im / (1 - ρ)) ^ 2 := by
  have h := congrArg (fun u : ℂ => (u ^ 2).re) (optimalSemicircleTransform_scale hρ₀ hρ₁ hz)
  simp [pow_two, Complex.mul_re, ellipseCoordinate] at h
  simp only [pow_two, Complex.mul_re]
  linear_combination h

theorem samplingFraction_weighted_coordinate_identity {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (z : ℂ) :
    samplingFraction ρ z + ρ * ((z.re / (1 + ρ)) ^ 2 - (z.im / (1 - ρ)) ^ 2) =
      z.re ^ 2 / (1 + ρ) + z.im ^ 2 / (1 - ρ) := by
  have hp : 1 + ρ ≠ 0 := by linarith
  have hm : 1 - ρ ≠ 0 := by linarith
  unfold samplingFraction
  field_simp
  ring

theorem optimal_sampling_potential_identity {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    -1 + samplingFraction ρ z - samplingFraction ρ z * Real.log (samplingFraction ρ z) +
      2 * samplingFraction ρ z * exteriorSemicircleFormula (ρ * samplingFraction ρ z)
        (optimalSemicircleTransform ρ z) = 2 * interiorPotential ρ z := by
  have hlog := optimalSemicircleTransform_log_identity hρ₀ hρ₁ hz
  have hsquare := optimalSemicircleTransform_real_square hρ₀ hρ₁ hz
  calc
    _ = -1 + samplingFraction ρ z + ρ * (samplingFraction ρ z ^ 2 *
        (optimalSemicircleTransform ρ z ^ 2).re) := by
      unfold exteriorSemicircleFormula
      linear_combination -(samplingFraction ρ z) * hlog
    _ = -1 + samplingFraction ρ z + ρ *
        ((z.re / (1 + ρ)) ^ 2 - (z.im / (1 - ρ)) ^ 2) := by rw [hsquare]
    _ = _ := by
      rw [add_assoc, samplingFraction_weighted_coordinate_identity hρ₀ hρ₁]
      unfold interiorPotential
      ring

end EllipticLaw
