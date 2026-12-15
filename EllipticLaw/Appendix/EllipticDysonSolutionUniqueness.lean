module

public import EllipticLaw.Appendix.EllipticDysonSolution

/-! # Uniqueness of the positive two-by-two Dyson solution -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem EllipticDysonSolution.coordinates {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    let r := s.v/(η+s.v)
    s.v = η*r/(1-r) ∧
      s.b.re = -r*z.re/(1+ρ*r) ∧ s.b.im = -r*z.im/(1-ρ*r) := by
  dsimp only
  let r := s.v/(η+s.v)
  have hr0 : 0 < r := div_pos s.v_pos (add_pos hη s.v_pos)
  have hr1 : r < 1 := (div_lt_one (add_pos hη s.v_pos)).mpr (by linarith)
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  have hp := (dysonRatio_denominator_pos ha ⟨hr0.le,hr1⟩).ne'
  have hm := (dysonRatio_numerator_pos ha ⟨hr0.le,hr1⟩).ne'
  have hv : s.v = η*r/(1-r) := by
    dsimp only [r]
    field_simp [(add_pos hη s.v_pos).ne',hη.ne']
    <;> ring
  have hoff := s.offDiagonal
  rw [s.denominator_eq hη] at hoff
  have hx := congrArg Complex.re hoff
  have hy := congrArg Complex.im hoff
  simp only [Complex.add_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal, mul_zero, add_zero, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, zero_mul, sub_zero, Complex.neg_re] at hx
  simp only [Complex.add_im, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal, mul_zero, zero_sub, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, zero_mul, add_zero, Complex.neg_im] at hy
  simp only [zero_div, add_zero, sub_zero, ← pow_two] at hx hy
  change s.b.re*r/(r^2)+ρ*s.b.re = -z.re at hx
  change s.b.im*r/(r^2)+ρ*(-s.b.im) = -z.im at hy
  have hx' : s.b.re*(1+ρ*r) = -r*z.re := by
    have hh := congrArg (fun t : ℝ => t*r) hx
    field_simp [hr0.ne'] at hh
    nlinarith
  have hy' : s.b.im*(1-ρ*r) = -r*z.im := by
    have hh := congrArg (fun t : ℝ => t*r) hy
    field_simp [hr0.ne'] at hh
    nlinarith
  exact ⟨hv,(eq_div_iff hp).mpr hx',(eq_div_iff hm).mpr hy'⟩

theorem EllipticDysonSolution.parameter_eq {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    s.v/(η+s.v) = ellipticDysonParameter ρ z η := by
  let r := s.v/(η+s.v)
  have hr0 : 0 < r := div_pos s.v_pos (add_pos hη s.v_pos)
  have hr1 : r < 1 := (div_lt_one (add_pos hη s.v_pos)).mpr (by linarith)
  obtain ⟨hv,hx,hy⟩ := s.coordinates hρ hρ1 hη
  change s.v = η*r/(1-r) at hv
  change s.b.re = -r*z.re/(1+ρ*r) at hx
  change s.b.im = -r*z.im/(1-ρ*r) at hy
  have hden := s.denominator_eq hη
  change s.v^2+Complex.normSq s.b = r at hden
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  have hp := (dysonRatio_denominator_pos ha ⟨hr0.le,hr1⟩).ne'
  have hm := (dysonRatio_numerator_pos ha ⟨hr0.le,hr1⟩).ne'
  have he : r*ellipticDysonScalar ρ z η r = s.v^2+Complex.normSq s.b := by
    rw [hv]
    simp only [Complex.normSq_apply, ← pow_two]
    rw [hx,hy]
    dsimp only [ellipticDysonScalar,dysonRatio]
    simp only [neg_mul,one_mul,← sub_eq_add_neg]
    field_simp [hp,hm,(sub_pos.mpr hr1).ne']
    <;> ring
  have hF : ellipticDysonScalar ρ z η r = 1 := by
    rw [hden] at he
    exact (mul_left_cancel₀ hr0.ne' (by simpa using he : r*ellipticDysonScalar ρ z η r = r*1))
  have hq := ellipticDysonParameter_spec hρ hρ1 hη z
  exact (ellipticDysonScalar_strictMonoOn hρ hρ1 hη z).injOn
    ⟨hr0.le,hr1⟩ ⟨hq.1.1.le,hq.1.2⟩ (hF.trans hq.2.symm)

theorem EllipticDysonSolution.values_eq {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    s.v = ellipticDysonV ρ z η ∧ s.b = ellipticDysonB ρ z η := by
  obtain ⟨hv,hx,hy⟩ := s.coordinates hρ hρ1 hη
  rw [s.parameter_eq hρ hρ1 hη] at hv hx hy
  refine ⟨hv,?_⟩
  apply Complex.ext
  · exact hx
  · exact hy

end EllipticLaw
