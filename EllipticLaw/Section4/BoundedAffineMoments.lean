module

public import EllipticLaw.Section4.ThirdMultiplierAction

/-! # Integrability and mixed moments for bounded complex affine variables -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem bounded_complex_affine_memLp (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (b c : ℂ) (p : ℝ≥0∞) :
    MemLp (fun z => b + c * z) p μ :=
  (memLp_const b).add ((MemLp.of_bound aestronglyMeasurable_id R hR).const_mul c)

theorem bounded_complex_affine_norm_power_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (b c : ℂ) (p : ℕ) :
    Integrable (fun z => ‖b + c * z‖ ^ p) μ :=
  (bounded_complex_affine_memLp μ hR b c p).integrable_norm_pow'

theorem bounded_complex_affine_mixed_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (b c : ℂ) (a d : ℕ) :
    Integrable (fun z => (b + c * z) ^ a * conj (b + c * z) ^ d) μ := by
  apply (bounded_complex_affine_norm_power_integrable μ hR b c (a + d)).mono'
    (by fun_prop)
  filter_upwards [] with z
  simp only [norm_mul, norm_pow, Complex.norm_conj, pow_add, le_refl]

theorem bounded_complex_affine_mixed_norm_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (b c : ℂ) (a d : ℕ) :
    ‖∫ z, (b + c * z) ^ a * conj (b + c * z) ^ d ∂μ‖ ≤ ∫ z, ‖b + c * z‖ ^ (a + d) ∂μ := by
  have hh := norm_integral_le_integral_norm (μ := μ)
    (fun z => (b + c * z) ^ a * conj (b + c * z) ^ d)
  simpa only [norm_mul, norm_pow, Complex.norm_conj, pow_add] using! hh

def affineCross (b c z : ℂ) : ℝ := (b * conj (c * z)).re

theorem affineCross_norm_square_bound (b c z : ℂ) :
    affineCross b c z ^ 2 ≤ ‖b‖ ^ 2 * ‖c * z‖ ^ 2 := by
  have hh := Complex.re_sq_le_normSq (b * conj (c * z))
  simpa only [affineCross, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_pow,
    pow_two, mul_assoc, mul_left_comm, mul_comm] using! hh

theorem affineCross_energy_identity (b c z : ℂ) :
    affineCross b c z * ‖c * z‖ ^ 2 = ((b * c * conj c ^ 2) * (z * conj z ^ 2)).re := by
  have he : (b * conj (c * z)) * ((‖c * z‖ ^ 2 : ℝ) : ℂ) =
      (b * c * conj c ^ 2) * (z * conj z ^ 2) := by
    rw [norm_sq_as_mul_conj]
    simp only [map_mul]
    ring
  have hh := congrArg Complex.re he
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hh
  simpa only [affineCross] using! hh

theorem affine_fourth_pointwise_bound (b c z : ℂ) :
    ‖b + c * z‖ ^ 4 ≤ ‖b‖ ^ 4 + 4 * ‖b‖ ^ 2 * affineCross b c z +
      6 * ‖b‖ ^ 2 * ‖c * z‖ ^ 2 + 4 * (affineCross b c z * ‖c * z‖ ^ 2) + ‖c * z‖ ^ 4 := by
  have he := Complex.normSq_add b (c * z)
  simp only [Complex.normSq_eq_norm_sq] at he
  have hr := affineCross_norm_square_bound b c z
  change ‖b + c * z‖ ^ 2 = ‖b‖ ^ 2 + ‖c * z‖ ^ 2 + 2 * affineCross b c z at he
  nlinarith [sq_nonneg (‖b + c * z‖ ^ 2 - (‖b‖ ^ 2 + ‖c * z‖ ^ 2 + 2 * affineCross b c z))]

end EllipticLaw.Section4
