module

public import EllipticLaw.Appendix.MatchingCavitySeries
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # Cavity series in the even-moment variable

Replacing the variable by its square recovers the full reciprocal series. This
allows the even root moments to use the usual one-step Catalan recurrence.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem powerSeries_expand_two_injective :
    Function.Injective (PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0) (R := ℝ)) := by
  intro f g h
  ext n
  have hh := congrArg (PowerSeries.coeff (2 * n)) h
  simpa only [PowerSeries.coeff_expand_mul] using! hh

theorem polynomial_powerSeries_expand_two (p : Polynomial ℝ) :
    ((Polynomial.expand ℝ 2 p : Polynomial ℝ) : PowerSeries ℝ) =
      PowerSeries.expand 2 (by norm_num) (p : PowerSeries ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Polynomial.coe_add] using congrArg₂ (· + ·) hp hq
  | monomial n a =>
    simp only [Polynomial.expand_monomial, Polynomial.coe_monomial, PowerSeries.expand_monomial,
      mul_comm]

theorem powerSeries_expand_two_inv (f : PowerSeries ℝ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.expand 2 (by norm_num) f⁻¹ =
      (PowerSeries.expand 2 (by norm_num) f)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simpa only [PowerSeries.constantCoeff_expand] using hf)).mpr
  rw [← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]

variable {ι : Type*} [LinearOrder ι]

def matchingHalfPolynomial (S : Profile ι) (ρ : ℝ) (J : Finset ι) : Polynomial ℝ :=
  ∑ M ∈ matchings J, Polynomial.C ((-ρ) ^ M.card * ∏ e ∈ M, S e.1 e.2) * Polynomial.X ^ M.card

theorem matchingHalfPolynomial_expand (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    Polynomial.expand ℝ 2 (matchingHalfPolynomial S ρ J) = matchingReciprocalRealPolynomial S ρ J := by
  classical
  simp only [matchingHalfPolynomial, matchingReciprocalRealPolynomial, map_sum, map_mul,
    map_pow, Polynomial.expand_C, Polynomial.expand_X, ← pow_mul, mul_comm]

def matchingHalfSeries (S : Profile ι) (ρ : ℝ) (J : Finset ι) : PowerSeries ℝ :=
  matchingHalfPolynomial S ρ J

theorem matchingHalfSeries_expand (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    PowerSeries.expand 2 (by norm_num) (matchingHalfSeries S ρ J) = matchingReciprocalSeries S ρ J := by
  rw [matchingHalfSeries, ← polynomial_powerSeries_expand_two, matchingHalfPolynomial_expand]
  rfl

@[simp] theorem matchingHalfSeries_constantCoeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    PowerSeries.constantCoeff (matchingHalfSeries S ρ J) = 1 := by
  have hh := congrArg PowerSeries.constantCoeff (matchingHalfSeries_expand S ρ J)
  simpa only [PowerSeries.constantCoeff_expand, matchingReciprocalSeries_constantCoeff] using! hh

def matchingEvenCavitySeries (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) : PowerSeries ℝ :=
  matchingHalfSeries S ρ (J.erase i) * (matchingHalfSeries S ρ J)⁻¹

theorem matchingEvenCavitySeries_expand (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) :
    PowerSeries.expand 2 (by norm_num) (matchingEvenCavitySeries S ρ J i) = matchingCavitySeries S ρ J i := by
  rw [matchingEvenCavitySeries, map_mul, powerSeries_expand_two_inv _ (by simp),
    matchingHalfSeries_expand, matchingHalfSeries_expand]
  rfl

@[simp] theorem matchingEvenCavitySeries_constantCoeff (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) :
    PowerSeries.constantCoeff (matchingEvenCavitySeries S ρ J i) = 1 := by
  simp [matchingEvenCavitySeries, PowerSeries.constantCoeff_inv]

theorem matchingEvenCavitySeries_of_not_mem (S : Profile ι) (ρ : ℝ) (J : Finset ι) {i : ι}
    (hi : i ∉ J) : matchingEvenCavitySeries S ρ J i = 1 := by
  apply powerSeries_expand_two_injective
  rw [matchingEvenCavitySeries_expand, matchingCavitySeries_of_not_mem S ρ J hi, map_one]

theorem matchingEvenCavitySeries_recursion (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (ρ : ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) :
    matchingEvenCavitySeries S ρ J i = 1 + PowerSeries.C ρ * PowerSeries.X *
      matchingEvenCavitySeries S ρ J i *
        ∑ j ∈ J.erase i, PowerSeries.C (S i j) * matchingEvenCavitySeries S ρ (J.erase i) j := by
  apply powerSeries_expand_two_injective
  simp only [map_add, map_one, map_mul, map_sum, PowerSeries.expand_C, PowerSeries.expand_X,
    matchingEvenCavitySeries_expand]
  exact matchingCavitySeries_recursion S hsym ρ J i hi

end EllipticLaw
