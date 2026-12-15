module

public import EllipticLaw.Appendix.MatchingReciprocal
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Real formal cavity series for weighted matching polynomials

The reciprocal polynomial has constant coefficient one. Its formal inverse and
vertex-deletion identity therefore give an exact recursive series, with no
analytic or asymptotic assumptions.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

def matchingReciprocalRealPolynomial (S : Profile ι) (ρ : ℝ) (J : Finset ι) : Polynomial ℝ :=
  ∑ M ∈ matchings J, Polynomial.C ((-ρ) ^ M.card * ∏ e ∈ M, S e.1 e.2) *
    Polynomial.X ^ (2 * M.card)

theorem matchingReciprocalRealPolynomial_map (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    (matchingReciprocalRealPolynomial S ρ J).map Complex.ofRealHom =
      matchingReciprocalPolynomial S (ρ : ℂ) J := by
  classical
  simp only [matchingReciprocalRealPolynomial, matchingReciprocalPolynomial, matchingReciprocalTerm,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_prod]

@[simp] theorem matchingReciprocalRealPolynomial_constantCoeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    (matchingReciprocalRealPolynomial S ρ J).coeff 0 = 1 := by
  apply Complex.ofReal_injective
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 0)
    (matchingReciprocalRealPolynomial_map S ρ J)
  simpa only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe,
    matchingReciprocalPolynomial_constantCoeff, Complex.ofReal_one] using! hh

theorem matchingReciprocalRealPolynomial_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (ρ : ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingReciprocalRealPolynomial S ρ J = matchingReciprocalRealPolynomial S ρ (J.erase i) -
      Polynomial.C ρ * Polynomial.X ^ 2 * ∑ j ∈ J.erase i, Polynomial.C (S i j) *
        matchingReciprocalRealPolynomial S ρ ((J.erase i).erase j) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_C, Polynomial.map_X, Complex.ofRealHom_eq_coe,
    matchingReciprocalRealPolynomial_map]
  exact matchingReciprocalPolynomial_delete S hsym (ρ : ℂ) J i hi

def matchingReciprocalSeries (S : Profile ι) (ρ : ℝ) (J : Finset ι) : PowerSeries ℝ :=
  matchingReciprocalRealPolynomial S ρ J

@[simp] theorem matchingReciprocalSeries_constantCoeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    PowerSeries.constantCoeff (matchingReciprocalSeries S ρ J) = 1 := by
  rw [matchingReciprocalSeries, Polynomial.constantCoeff_coe,
    matchingReciprocalRealPolynomial_constantCoeff]

theorem matchingReciprocalSeries_mul_inv (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    matchingReciprocalSeries S ρ J * (matchingReciprocalSeries S ρ J)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem matchingReciprocalSeries_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (ρ : ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingReciprocalSeries S ρ J = matchingReciprocalSeries S ρ (J.erase i) -
      PowerSeries.C ρ * PowerSeries.X ^ 2 * ∑ j ∈ J.erase i, PowerSeries.C (S i j) *
        matchingReciprocalSeries S ρ ((J.erase i).erase j) := by
  have hh := congrArg Polynomial.coeToPowerSeries.ringHom
    (matchingReciprocalRealPolynomial_delete S hsym ρ J i hi)
  simpa only [map_sub, map_mul, map_pow, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X, matchingReciprocalSeries] using! hh

def matchingCavitySeries (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) : PowerSeries ℝ :=
  matchingReciprocalSeries S ρ (J.erase i) * (matchingReciprocalSeries S ρ J)⁻¹

@[simp] theorem matchingCavitySeries_constantCoeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) :
    PowerSeries.constantCoeff (matchingCavitySeries S ρ J i) = 1 := by
  simp [matchingCavitySeries, PowerSeries.constantCoeff_inv]

theorem matchingCavitySeries_of_not_mem (S : Profile ι) (ρ : ℝ) (J : Finset ι) {i : ι}
    (hi : i ∉ J) : matchingCavitySeries S ρ J i = 1 := by
  rw [matchingCavitySeries, Finset.erase_eq_of_notMem hi, matchingReciprocalSeries_mul_inv]

theorem matchingCavitySeries_mul_denominator (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (ρ : ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingCavitySeries S ρ J i *
      (1 - PowerSeries.C ρ * PowerSeries.X ^ 2 *
        ∑ j ∈ J.erase i, PowerSeries.C (S i j) * matchingCavitySeries S ρ (J.erase i) j) = 1 := by
  let A := matchingReciprocalSeries S ρ J
  let B := matchingReciprocalSeries S ρ (J.erase i)
  let T := ∑ j ∈ J.erase i, PowerSeries.C (S i j) *
    matchingReciprocalSeries S ρ ((J.erase i).erase j)
  have hA : A * A⁻¹ = 1 := matchingReciprocalSeries_mul_inv S ρ J
  have hB : B * B⁻¹ = 1 := matchingReciprocalSeries_mul_inv S ρ (J.erase i)
  have hdel : A = B - PowerSeries.C ρ * PowerSeries.X ^ 2 * T :=
    matchingReciprocalSeries_delete S hsym ρ J i hi
  have hs : (∑ j ∈ J.erase i, PowerSeries.C (S i j) * matchingCavitySeries S ρ (J.erase i) j) =
      T * B⁻¹ := by
    simp only [matchingCavitySeries, T, B, Finset.sum_mul, mul_assoc]
  rw [hs]
  have hd : 1 - PowerSeries.C ρ * PowerSeries.X ^ 2 * (T * B⁻¹) = A * B⁻¹ := by
    rw [hdel, sub_mul, hB]
    ring
  rw [hd]
  change (B * A⁻¹) * (A * B⁻¹) = 1
  calc
    _ = (A * A⁻¹) * (B * B⁻¹) := by ring
    _ = 1 := by rw [hA, hB, one_mul]

theorem matchingCavitySeries_recursion (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (ρ : ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingCavitySeries S ρ J i = 1 + PowerSeries.C ρ * PowerSeries.X ^ 2 *
      matchingCavitySeries S ρ J i *
        ∑ j ∈ J.erase i, PowerSeries.C (S i j) * matchingCavitySeries S ρ (J.erase i) j := by
  have hh := matchingCavitySeries_mul_denominator S hsym ρ J i hi
  linear_combination hh

end EllipticLaw
