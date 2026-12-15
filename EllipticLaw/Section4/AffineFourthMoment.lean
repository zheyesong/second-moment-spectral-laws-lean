module

public import EllipticLaw.Section4.BoundedAffineMoments

/-! # A direct fourth-moment bound for a shifted complex entry -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem affineCross_integrable_mean (L : CenteredUnitLaw) (b c : ℂ) :
    Integrable (affineCross b c) L.law ∧ (∫ z, affineCross b c z ∂L.law) = 0 := by
  have hiConj : Integrable (fun z : ℂ => conj z) L.law :=
    (complex_memLp_conj L.memLp).integrable (by norm_num)
  have hi := hiConj.const_mul (b * conj c)
  have he : affineCross b c = fun z => ((b * conj c) * conj z).re := by
    funext z
    simp only [affineCross, map_mul, mul_assoc]
  rw [he]
  refine ⟨by simpa only using! hi.re, ?_⟩
  have hh := integral_re hi
  rw [integral_const_mul, integral_conj, L.centered] at hh
  simpa only [mul_zero, map_zero] using! hh

theorem affineCross_energy_integrable_mean (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ z ∂L.law, ‖z‖ ≤ R)
    (hThird : (∫ z : ℂ, z * conj z ^ 2 ∂L.law) = 0) (b c : ℂ) :
    Integrable (fun z => affineCross b c z * ‖c * z‖ ^ 2) L.law ∧
      (∫ z, affineCross b c z * ‖c * z‖ ^ 2 ∂L.law) = 0 := by
  have hiMono : Integrable (fun z : ℂ => z * conj z ^ 2) L.law := by
    simpa only [pow_one] using! bounded_complex_mixedMoment_integrable L.law hR 1 2
  have hi := hiMono.const_mul (b * c * conj c ^ 2)
  have he : (fun z => affineCross b c z * ‖c * z‖ ^ 2) =
      fun z => ((b * c * conj c ^ 2) * (z * conj z ^ 2)).re :=
    funext (affineCross_energy_identity b c)
  rw [he]
  refine ⟨by simpa only using! hi.re, ?_⟩
  have hh := integral_re hi
  rw [integral_const_mul, hThird] at hh
  simpa only [mul_zero, map_zero] using! hh

theorem bounded_affine_fourth_moment_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ z ∂L.law, ‖z‖ ≤ R)
    (hThird : (∫ z : ℂ, z * conj z ^ 2 ∂L.law) = 0) (b c : ℂ) :
    (∫ z, ‖b + c * z‖ ^ 4 ∂L.law) ≤
      ‖b‖ ^ 4 + 6 * ‖b‖ ^ 2 * ‖c‖ ^ 2 + ‖c‖ ^ 4 * ∫ z, ‖z‖ ^ 4 ∂L.law := by
  have hRmean := affineCross_integrable_mean L b c
  have hRTmean := affineCross_energy_integrable_mean L hR hThird b c
  have hT : Integrable (fun z => ‖c * z‖ ^ 2) L.law :=
    (L.memLp.const_mul c).integrable_norm_pow'
  have hT4 : Integrable (fun z => ‖c * z‖ ^ 4) L.law := by
    simpa only [zero_add] using! bounded_complex_affine_norm_power_integrable L.law hR 0 c 4
  have hTmean : (∫ z, ‖c * z‖ ^ 2 ∂L.law) = ‖c‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow]
    rw [integral_const_mul, L.variance, mul_one]
  have hT4mean : (∫ z, ‖c * z‖ ^ 4 ∂L.law) = ‖c‖ ^ 4 * ∫ z, ‖z‖ ^ 4 ∂L.law := by
    simp_rw [norm_mul, mul_pow]
    exact integral_const_mul _ _
  have hi₁ := (integrable_const (‖b‖ ^ 4)).add (hRmean.1.const_mul (4 * ‖b‖ ^ 2))
  change Integrable (fun z => ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c z) L.law at hi₁
  have hi₂ := hi₁.add (hT.const_mul (6 * ‖b‖ ^ 2))
  change Integrable (fun z => ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c z + 6 * ‖b‖ ^ 2 * ‖c * z‖ ^ 2) L.law at hi₂
  have hi₃ := hi₂.add (hRTmean.1.const_mul 4)
  change Integrable (fun z => ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c z +
    6 * ‖b‖ ^ 2 * ‖c * z‖ ^ 2 + 4 * (affineCross b c z * ‖c * z‖ ^ 2)) L.law at hi₃
  have hi₄ := hi₃.add hT4
  have hh := integral_mono (bounded_complex_affine_norm_power_integrable L.law hR b c 4) hi₄
    (affine_fourth_pointwise_bound b c)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi₃ hT4, integral_add hi₂ (hRTmean.1.const_mul 4),
    integral_add hi₁ (hT.const_mul (6 * ‖b‖ ^ 2)),
    integral_add (integrable_const _) (hRmean.1.const_mul (4 * ‖b‖ ^ 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
    hRmean.2, hRTmean.2, hTmean, hT4mean] at hh
  simpa only [mul_zero, add_zero, smul_eq_mul, mul_assoc] using! hh

end EllipticLaw.Section4
