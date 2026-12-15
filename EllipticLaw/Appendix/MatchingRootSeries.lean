module

public import EllipticLaw.Appendix.MatchingReciprocalRootCofactors
public import EllipticLaw.Appendix.MatchingCavityConvergence

/-! # Geometric root series and complex reciprocal matching ratios -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def rootGeometricSeries (w : ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n => w ^ n)

@[simp] theorem rootGeometricSeries_coeff (w : ℂ) (n : ℕ) :
    PowerSeries.coeff n (rootGeometricSeries w) = w ^ n := PowerSeries.coeff_mk _ _

theorem rootGeometricSeries_mul_linear (w : ℂ) :
    rootGeometricSeries w * (1 - PowerSeries.C w * PowerSeries.X) = 1 := by
  have he : rootGeometricSeries w * (1 - PowerSeries.C w * PowerSeries.X) =
      rootGeometricSeries w - PowerSeries.C w * (rootGeometricSeries w * PowerSeries.X) := by ring
  rw [he]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, rootGeometricSeries_coeff, pow_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero, PowerSeries.coeff_zero_one]
  | succ n =>
    simp only [map_sub, rootGeometricSeries_coeff, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
    rw [pow_succ]
    ring

theorem rootGeometricSeries_eq_inverse (w : ℂ) :
    rootGeometricSeries w = (1 - PowerSeries.C w * PowerSeries.X)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
  exact rootGeometricSeries_mul_linear w

theorem powerSeries_delete_factor_inverse (a b : PowerSeries ℂ) (hb : PowerSeries.constantCoeff b ≠ 0) :
    b * (a * b)⁻¹ = a⁻¹ := by
  rw [PowerSeries.mul_inv_rev, ← mul_assoc, PowerSeries.mul_inv_cancel b hb, one_mul]

theorem powerSeries_ofReal_inverse (f : PowerSeries ℝ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map Complex.ofRealHom f⁻¹ = (PowerSeries.map Complex.ofRealHom f)⁻¹ := by
  have hc : PowerSeries.constantCoeff (PowerSeries.map Complex.ofRealHom f) ≠ 0 := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Complex.ofRealHom_eq_coe]
    apply Complex.ofReal_ne_zero.mpr
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using! hf
  apply (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr
  rw [← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]

variable {ι : Type*} [LinearOrder ι]

def matchingComplexReciprocalSeries (S : Profile ι) (τ : ℂ) (J : Finset ι) : PowerSeries ℂ :=
  matchingReciprocalPolynomial S τ J

def matchingComplexCavitySeries (S : Profile ι) (τ : ℂ) (J : Finset ι) (i : ι) : PowerSeries ℂ :=
  matchingComplexReciprocalSeries S τ (J.erase i) * (matchingComplexReciprocalSeries S τ J)⁻¹

@[simp] theorem matchingComplexReciprocalSeries_constantCoeff (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    PowerSeries.constantCoeff (matchingComplexReciprocalSeries S τ J) = 1 := by
  rw [matchingComplexReciprocalSeries, Polynomial.constantCoeff_coe,
    matchingReciprocalPolynomial_constantCoeff]

theorem matchingReciprocalSeries_map_ofReal (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    PowerSeries.map Complex.ofRealHom (matchingReciprocalSeries S ρ J) =
      matchingComplexReciprocalSeries S (ρ : ℂ) J := by
  rw [matchingReciprocalSeries, ← Polynomial.polynomial_map_coe, matchingReciprocalRealPolynomial_map]
  rfl

theorem matchingCavitySeries_map_ofReal (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) :
    PowerSeries.map Complex.ofRealHom (matchingCavitySeries S ρ J i) =
      matchingComplexCavitySeries S (ρ : ℂ) J i := by
  rw [matchingCavitySeries, map_mul, powerSeries_ofReal_inverse _ (by simp),
    matchingReciprocalSeries_map_ofReal, matchingReciprocalSeries_map_ofReal]
  rfl

theorem matchingComplexCavitySeries_even_coeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) (n : ℕ) :
    PowerSeries.coeff (2 * n) (matchingComplexCavitySeries S (ρ : ℂ) J i) =
      (matchingCavityMoment S ρ J i n : ℂ) := by
  rw [← matchingCavitySeries_map_ofReal, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe,
    ← matchingEvenCavitySeries_expand, PowerSeries.coeff_expand_mul]
  rfl

theorem matchingComplexCavitySeries_odd_coeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (matchingComplexCavitySeries S (ρ : ℂ) J i) = 0 := by
  rw [← matchingCavitySeries_map_ofReal, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe,
    ← matchingEvenCavitySeries_expand,
    PowerSeries.coeff_expand_of_not_dvd (h := by omega), Complex.ofReal_zero]

end EllipticLaw
