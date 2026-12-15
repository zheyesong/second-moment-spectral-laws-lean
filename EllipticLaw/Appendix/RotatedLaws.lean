module

public import EllipticLaw.Appendix.SpectralRotation
public import EllipticLaw.Appendix.PairMoments

/-! # Unit-complex rotation of the actual pair and diagonal laws -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem unit_norm_complex_ne_zero {c : ℂ} (hc : ‖c‖ = 1) : c ≠ 0 := by
  intro hzero
  norm_num [hzero] at hc

theorem unit_norm_mul_conj {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  rw [← norm_sq_as_mul_conj, hc]
  norm_num

theorem rotated_product (c u v : ℂ) : (c * u) * (c * v) = c ^ 2 * (u * v) := by ring

theorem rotated_conjugate_product {c : ℂ} (hc : ‖c‖ = 1) (u v : ℂ) :
    (c * u) * conj (c * v) = u * conj v := by
  rw [map_mul]
  calc
    _ = (c * conj c) * (u * conj v) := by ring
    _ = _ := by rw [unit_norm_mul_conj hc, one_mul]

def PairLaw.rotate (P : PairLaw) (c : ℂ) (hc : ‖c‖ = 1) : PairLaw where
  dim := P.dim
  dim_pos := P.dim_pos
  dim_le_four := P.dim_le_four
  law := P.law
  probability := P.probability
  U := c • P.U
  V := c • P.V
  faithful := by
    intro x y hxy
    apply P.faithful
    apply Prod.ext
    · apply mul_left_cancel₀ (unit_norm_complex_ne_zero hc)
      exact congrArg Prod.fst hxy
    · apply mul_left_cancel₀ (unit_norm_complex_ne_zero hc)
      exact congrArg Prod.snd hxy
  bounded_density := P.bounded_density
  integrable_U := P.integrable_U.const_mul c
  integrable_V := P.integrable_V.const_mul c
  centered_U := by
    change (∫ x, c * P.U x ∂P.law) = 0
    rw [integral_const_mul, P.centered_U, mul_zero]
  centered_V := by
    change (∫ x, c * P.V x ∂P.law) = 0
    rw [integral_const_mul, P.centered_V, mul_zero]
  square_integrable_U := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using! P.square_integrable_U
  square_integrable_V := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using! P.square_integrable_V
  variance_U := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using! P.variance_U
  variance_V := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using! P.variance_V
  mixed_integrable := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, rotated_product, norm_mul, norm_pow, hc,
      one_pow, one_mul] using! P.mixed_integrable
  tau_lt_one := by
    change ‖∫ x, (c * P.U x) * (c * P.V x) ∂P.law‖ < 1
    simp_rw [rotated_product]
    rw [integral_const_mul, norm_mul, norm_pow, hc, one_pow, one_mul]
    exact P.tau_lt_one
  kappa_lt_one := by
    change ‖∫ x, (c * P.U x) * conj (c * P.V x) ∂P.law‖ < 1
    simp_rw [rotated_conjugate_product hc]
    exact P.kappa_lt_one

def DiagonalLaw.rotate (D : DiagonalLaw) (c : ℂ) (hc : ‖c‖ = 1) : DiagonalLaw where
  dim := D.dim
  dim_pos := D.dim_pos
  dim_le_two := D.dim_le_two
  law := D.law
  probability := D.probability
  label := c • D.label
  faithful := by
    intro x y hxy
    apply D.faithful
    exact mul_left_cancel₀ (unit_norm_complex_ne_zero hc) hxy
  bounded_density := D.bounded_density
  integrable_label := D.integrable_label.const_mul c
  centered := by
    change (∫ x, c * D.label x ∂D.law) = 0
    rw [integral_const_mul, D.centered, mul_zero]
  square_integrable := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using! D.square_integrable
  variance := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using! D.variance

theorem PairLaw.rotate_tau (P : PairLaw) (c : ℂ) (hc : ‖c‖ = 1) :
    (P.rotate c hc).tau = c ^ 2 * P.tau := by
  change (∫ x, (c * P.U x) * (c * P.V x) ∂P.law) = c ^ 2 * P.tau
  simp_rw [rotated_product]
  rw [integral_const_mul]
  rfl

theorem PairLaw.rotate_kappa (P : PairLaw) (c : ℂ) (hc : ‖c‖ = 1) :
    (P.rotate c hc).kappa = P.kappa := by
  change (∫ x, (c * P.U x) * conj (c * P.V x) ∂P.law) = P.kappa
  simp_rw [rotated_conjugate_product hc]
  rfl

theorem PairLaw.rotate_rho (P : PairLaw) (c : ℂ) (hc : ‖c‖ = 1) :
    (P.rotate c hc).rho = P.rho := by
  rw [PairLaw.rho, PairLaw.rotate_tau, norm_mul, norm_pow, hc, one_pow, one_mul]
  rfl

theorem PairLaw.rotate_gamma (P : PairLaw) (c : ℂ) (hc : ‖c‖ = 1) :
    (P.rotate c hc).gamma = P.gamma := by
  unfold PairLaw.gamma
  rw [PairLaw.rotate_tau]
  change (∫ x, ‖(c * P.U x) * (c * P.V x) - c ^ 2 * P.tau‖ ^ 2 ∂P.law) = P.gamma
  simp_rw [rotated_product, ← mul_sub, norm_mul, norm_pow, hc, one_pow, one_mul]
  rfl

theorem sampleMeasure_rotate (P : PairLaw) (D : DiagonalLaw) (c : ℂ) (hc : ‖c‖ = 1) (n : ℕ) :
    sampleMeasure (P.rotate c hc) (D.rotate c hc) n = sampleMeasure P D n := rfl

theorem reciprocalMatrix_rotate (P : PairLaw) (D : DiagonalLaw) (c : ℂ) (hc : ‖c‖ = 1)
    {n : ℕ} (S : Profile (Fin n)) (x : SampleSpace P D n) :
    reciprocalMatrix (P.rotate c hc) (D.rotate c hc) S x = c • reciprocalMatrix P D S x := by
  ext i j
  by_cases hij : i < j <;> by_cases hji : j < i <;>
    simp [reciprocalMatrix, PairLaw.rotate, DiagonalLaw.rotate, hij, hji, mul_left_comm]

theorem normalizedLogDet_rotate_laws (P : PairLaw) (D : DiagonalLaw) (c : ℂ) (hc : ‖c‖ = 1)
    {n : ℕ} (S : Profile (Fin n)) (x : SampleSpace P D n) (z : ℂ) :
    normalizedLogDet (reciprocalMatrix (P.rotate c hc) (D.rotate c hc) S x) (c * z) =
      normalizedLogDet (reciprocalMatrix P D S x) z := by
  rw [reciprocalMatrix_rotate, normalizedLogDet_rotation _ hc]

end EllipticLaw
