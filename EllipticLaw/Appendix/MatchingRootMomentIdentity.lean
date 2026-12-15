module

public import EllipticLaw.Appendix.MatchingRootSeries

/-! # Actual matching-root powers equal the cavity coefficients

The identity is finite and exact. It does not assume a limiting root measure.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

theorem matchingComplexReciprocalSeries_vertex_root_cofactors
    (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (∑ i ∈ J, matchingComplexReciprocalSeries S τ (J.erase i)) =
      ((matchingPolynomial S τ J).roots.map
        (fun w => (reciprocalRootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w) :
          PowerSeries ℂ))).sum := by
  have hh := congrArg Polynomial.coeToPowerSeries.ringHom
    (matchingReciprocalPolynomial_vertex_root_cofactors S τ J)
  simpa only [map_sum, map_multiset_sum, Multiset.map_map, Function.comp_def,
    Polynomial.coeToPowerSeries.ringHom_apply, matchingComplexReciprocalSeries] using! hh

theorem matchingComplexReciprocalSeries_root_factor
    (S : Profile ι) (τ : ℂ) (J : Finset ι) {w : ℂ} (hw : w ∈ (matchingPolynomial S τ J).roots) :
    matchingComplexReciprocalSeries S τ J = (1 - PowerSeries.C w * PowerSeries.X) *
      (reciprocalRootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w) : PowerSeries ℂ) := by
  have hp := (matchingReciprocalPolynomial_root_factorization S τ J).trans
    (reciprocalRootFactorPolynomial_delete hw)
  have hh := congrArg Polynomial.coeToPowerSeries.ringHom hp
  simpa only [map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X, matchingComplexReciprocalSeries] using! hh

theorem matchingComplexCavitySeries_sum_eq_root_geometric
    (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (∑ i ∈ J, matchingComplexCavitySeries S τ J i) =
      ((matchingPolynomial S τ J).roots.map rootGeometricSeries).sum := by
  classical
  calc
    _ = (∑ i ∈ J, matchingComplexReciprocalSeries S τ (J.erase i)) *
        (matchingComplexReciprocalSeries S τ J)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (((matchingPolynomial S τ J).roots.map
        (fun w => (reciprocalRootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w) :
          PowerSeries ℂ))).sum) * (matchingComplexReciprocalSeries S τ J)⁻¹ := by
      rw [matchingComplexReciprocalSeries_vertex_root_cofactors]
    _ = ((matchingPolynomial S τ J).roots.map
        (fun w => (reciprocalRootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w) :
          PowerSeries ℂ) * (matchingComplexReciprocalSeries S τ J)⁻¹)).sum :=
      Multiset.sum_map_mul_right.symm
    _ = _ := by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro w hw
      rw [matchingComplexReciprocalSeries_root_factor S τ J hw,
        powerSeries_delete_factor_inverse _ _ (by
          rw [Polynomial.constantCoeff_coe, reciprocalRootFactorPolynomial_constantCoeff]
          exact one_ne_zero),
        ← rootGeometricSeries_eq_inverse]

theorem matchingPolynomial_root_power_sum (S : Profile ι) (τ : ℂ) (J : Finset ι) (n : ℕ) :
    (((matchingPolynomial S τ J).roots).map (fun w => w ^ n)).sum =
      ∑ i ∈ J, PowerSeries.coeff n (matchingComplexCavitySeries S τ J i) := by
  have hh := congrArg (PowerSeries.coeff n) (matchingComplexCavitySeries_sum_eq_root_geometric S τ J)
  simpa only [map_sum, map_multiset_sum, Multiset.map_map, Function.comp_def,
    rootGeometricSeries_coeff] using! hh.symm

theorem matchingPolynomial_even_root_power_sum (S : Profile ι) (ρ : ℝ) (J : Finset ι) (n : ℕ) :
    (((matchingPolynomial S (ρ : ℂ) J).roots).map (fun w => w ^ (2 * n))).sum =
      ((∑ i ∈ J, matchingCavityMoment S ρ J i n : ℝ) : ℂ) := by
  rw [matchingPolynomial_root_power_sum]
  simp only [matchingComplexCavitySeries_even_coeff, Complex.ofReal_sum]

theorem matchingPolynomial_odd_root_power_sum (S : Profile ι) (ρ : ℝ) (J : Finset ι) (n : ℕ) :
    (((matchingPolynomial S (ρ : ℂ) J).roots).map (fun w => w ^ (2 * n + 1))).sum = 0 := by
  rw [matchingPolynomial_root_power_sum]
  simp only [matchingComplexCavitySeries_odd_coeff, Finset.sum_const_zero]

theorem matchingRootMeasure_even_moment (S : Profile ι) (ρ : ℝ) (J : Finset ι) (n : ℕ) :
    (∫ w, w ^ (2 * n) ∂matchingRootMeasure S (ρ : ℂ) J) =
      ((∑ i ∈ J, matchingCavityMoment S ρ J i n : ℝ) : ℂ) / (J.card : ℂ) := by
  rw [integral_matchingRootMeasure_complex, matchingPolynomial_even_root_power_sum]

theorem matchingRootMeasure_odd_moment (S : Profile ι) (ρ : ℝ) (J : Finset ι) (n : ℕ) :
    (∫ w, w ^ (2 * n + 1) ∂matchingRootMeasure S (ρ : ℂ) J) = 0 := by
  rw [integral_matchingRootMeasure_complex, matchingPolynomial_odd_root_power_sum, zero_div]

end EllipticLaw
