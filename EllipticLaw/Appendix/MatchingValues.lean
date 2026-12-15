module

public import EllipticLaw.Appendix.MatchingRecurrence

/-!
# Appendix A.1-A.2: matching values and their finite continued fractions
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

abbrev matchingValue (S : Profile ι) (τ : ℂ) (J : Finset ι) (z : ℂ) : ℂ :=
  (matchingPolynomial S τ J).eval z

@[simp] theorem matchingValue_empty (S : Profile ι) (τ z : ℂ) : matchingValue S τ ∅ z = 1 := by
  simp [matchingValue]

theorem matchingValue_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∈ J) (z : ℂ) :
    matchingValue S τ J z = z * matchingValue S τ (J.erase i) z -
      τ * ∑ j ∈ J.erase i, (S i j : ℂ) * matchingValue S τ ((J.erase i).erase j) z := by
  have h := congrArg (Polynomial.eval z) (matchingPolynomial_delete S hsym τ J i hi)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_finsetSum] using h

theorem matchingValue_conj (S : Profile ι) (τ : ℂ) (J : Finset ι) (z : ℂ) :
    matchingValue S (conj τ) J (conj z) = conj (matchingValue S τ J z) := by
  simp only [matchingValue, matchingPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [map_sum, map_mul, map_pow, map_neg, map_prod, Complex.conj_ofReal]

theorem matchingValue_conj_real (S : Profile ι) (ρ : ℝ) (J : Finset ι) (z : ℂ) :
    matchingValue S (ρ : ℂ) J (conj z) = conj (matchingValue S (ρ : ℂ) J z) := by
  simpa only [Complex.conj_ofReal] using matchingValue_conj S (ρ : ℂ) J z

def matchingDenominator (S : Profile ι) (τ : ℂ) (J : Finset ι) (i : ι) (z : ℂ) : ℂ :=
  z - τ * ∑ j ∈ J.erase i, (S i j : ℂ) *
    (matchingValue S τ ((J.erase i).erase j) z / matchingValue S τ (J.erase i) z)

theorem matchingValue_factor_delete (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∈ J) (z : ℂ)
    (hn : matchingValue S τ (J.erase i) z ≠ 0) :
    matchingValue S τ J z = matchingValue S τ (J.erase i) z * matchingDenominator S τ J i z := by
  rw [matchingValue_delete S hsym τ J i hi z]
  unfold matchingDenominator
  have hs : (∑ j ∈ J.erase i, (S i j : ℂ) *
      (matchingValue S τ ((J.erase i).erase j) z / matchingValue S τ (J.erase i) z)) =
      (∑ j ∈ J.erase i, (S i j : ℂ) * matchingValue S τ ((J.erase i).erase j) z) /
        matchingValue S τ (J.erase i) z := by
    calc
      _ = ∑ j ∈ J.erase i, ((S i j : ℂ) * matchingValue S τ ((J.erase i).erase j) z) /
          matchingValue S τ (J.erase i) z := Finset.sum_congr rfl (fun j _ => (mul_div_assoc _ _ _).symm)
      _ = _ := (Finset.sum_div _ _ _).symm
  rw [hs]
  field_simp [hn]

theorem div_mul_eq_inverse {a b : ℂ} (ha : a ≠ 0) : a / (a * b) = b⁻¹ := by
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (a * a⁻¹) * b⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]

theorem matchingRatio_eq_inverse_denominator (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (τ : ℂ) (J : Finset ι) (i : ι) (hi : i ∈ J) (z : ℂ)
    (hn : matchingValue S τ (J.erase i) z ≠ 0) :
    matchingValue S τ (J.erase i) z / matchingValue S τ J z =
      (matchingDenominator S τ J i z)⁻¹ := by
  rw [matchingValue_factor_delete S hsym τ J i hi z hn]
  exact div_mul_eq_inverse hn

end EllipticLaw
