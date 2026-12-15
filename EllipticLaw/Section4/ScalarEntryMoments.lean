module

public import EllipticLaw.Section4.AffineFourthMoment
public import EllipticLaw.Appendix.PairMoments
public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz

/-! # Scalar entry moment identities for the direct fourth-moment proof -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem CenteredUnitLaw.affine_secondMoment (L : CenteredUnitLaw) (b c : ℂ) :
    (∫ z, ‖b + c * z‖ ^ 2 ∂L.law) = ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  have hi : MemLp (fun z : ℂ => b + c * z) 2 L.law := (memLp_const b).add (L.memLp.const_mul c)
  have hMean : (∫ z : ℂ, b + c * z ∂L.law) = b := by
    rw [integral_add (integrable_const b) (L.integrable.const_mul c), integral_const,
      probReal_univ, one_smul, integral_const_mul, L.centered, mul_zero, add_zero]
  have hh := complex_variance_identity hi
  rw [hMean] at hh
  have he : (∫ z : ℂ, ‖b + c * z - b‖ ^ 2 ∂L.law) = ‖c‖ ^ 2 := by
    simp only [add_sub_cancel_left, norm_mul, mul_pow]
    rw [integral_const_mul, L.variance, mul_one]
  rw [he] at hh
  linarith

theorem scaled_mixedMoment (μ : Measure ℂ) (c : ℂ) (a b : ℕ) :
    (∫ z : ℂ, (c * z) ^ a * conj (c * z) ^ b ∂μ) =
      (c ^ a * conj c ^ b) * ∫ z : ℂ, z ^ a * conj z ^ b ∂μ := by
  have he (z : ℂ) : (c * z) ^ a * conj (c * z) ^ b =
      (c ^ a * conj c ^ b) * (z ^ a * conj z ^ b) := by
    simp only [map_mul, mul_pow]
    ring
  simp_rw [he]
  exact integral_const_mul _ _

theorem centered_third_scaled_mixed_zero (L : CenteredUnitLaw)
    (hThird : ∀ a b : ℕ, a + b = 3 → (∫ z : ℂ, z ^ a * conj z ^ b ∂L.law) = 0)
    (c : ℂ) (a b : ℕ) (hab : a + b = 1 ∨ a + b = 3) :
    (∫ z : ℂ, (c * z) ^ a * conj (c * z) ^ b ∂L.law) = 0 := by
  rw [scaled_mixedMoment]
  have hh : (∫ z : ℂ, z ^ a * conj z ^ b ∂L.law) = 0 := by
    obtain hab | hab := hab
    · have he : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [pow_zero, pow_one, one_mul]
        rw [integral_conj (f := fun z : ℂ => z), L.centered]
        exact map_zero _
      · simpa only [pow_one, pow_zero, mul_one] using L.centered
    · exact hThird a b hab
  rw [hh, mul_zero]

theorem CenteredUnitLaw.fourthMoment_one_le (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ z ∂L.law, ‖z‖ ≤ R) : 1 ≤ ∫ z : ℂ, ‖z‖ ^ 4 ∂L.law := by
  have hi : Integrable (fun z : ℂ => (‖z‖ ^ 2) ^ 2) L.law := by
    simpa only [zero_add, one_mul, ← pow_mul] using!
      bounded_complex_affine_norm_power_integrable L.law hR 0 1 4
  have hh := integral_square_le_mass_mul_square_integral L.law L.square_integrable hi
  simpa only [L.variance, one_pow, probReal_univ, one_mul, ← pow_mul] using! hh

end EllipticLaw.Section4
