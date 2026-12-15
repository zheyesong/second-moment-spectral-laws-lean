module

public import EllipticLaw.Appendix.MatchingEvenSeries
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! # Nonnegative cavity coefficients and Catalan bounds

These are coefficients of the actual reciprocal matching ratios. The bounds
are uniform over all vertex-deleted subsets and finite matrix sizes.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

def matchingCavityMoment (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (matchingEvenCavitySeries S ρ J i)

@[simp] theorem matchingCavityMoment_zero (S : Profile ι) (ρ : ℝ) (J : Finset ι) (i : ι) :
    matchingCavityMoment S ρ J i 0 = 1 := by
  rw [matchingCavityMoment, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    matchingEvenCavitySeries_constantCoeff]

theorem matchingCavityMoment_of_not_mem (S : Profile ι) (ρ : ℝ) (J : Finset ι)
    {i : ι} (hi : i ∉ J) (n : ℕ) : matchingCavityMoment S ρ J i n = if n = 0 then 1 else 0 := by
  rw [matchingCavityMoment, matchingEvenCavitySeries_of_not_mem S ρ J hi, PowerSeries.coeff_one]

theorem matchingCavityMoment_succ (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (ρ : ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) (n : ℕ) :
    matchingCavityMoment S ρ J i (n + 1) = ρ *
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, matchingCavityMoment S ρ J i p.1 *
        ∑ j ∈ J.erase i, S i j * matchingCavityMoment S ρ (J.erase i) j p.2 := by
  have hh := congrArg (PowerSeries.coeff (n + 1))
    (matchingEvenCavitySeries_recursion S hsym ρ J i hi)
  have hf : PowerSeries.C ρ * PowerSeries.X * matchingEvenCavitySeries S ρ J i *
      (∑ j ∈ J.erase i, PowerSeries.C (S i j) * matchingEvenCavitySeries S ρ (J.erase i) j) =
      PowerSeries.C ρ * (PowerSeries.X * (matchingEvenCavitySeries S ρ J i *
        ∑ j ∈ J.erase i, PowerSeries.C (S i j) * matchingEvenCavitySeries S ρ (J.erase i) j)) := by ring
  rw [hf, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul] at hh
  simpa only [map_sum, PowerSeries.coeff_C_mul, matchingCavityMoment] using! hh

theorem matchingCavityMoment_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (J : Finset ι) (i : ι) (n : ℕ) : 0 ≤ matchingCavityMoment S ρ J i n := by
  classical
  induction n using Nat.strong_induction_on generalizing J i with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases hi : i ∈ J
      · rw [matchingCavityMoment_succ S hsym ρ J i hi n]
        apply mul_nonneg hρ
        apply Finset.sum_nonneg
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        apply mul_nonneg (ih p.1 (by omega) J i)
        apply Finset.sum_nonneg
        intro j hj
        exact mul_nonneg (hS i j) (ih p.2 (by omega) (J.erase i) j)
      · rw [matchingCavityMoment_of_not_mem S ρ J hi]
        simp

theorem catalan_weighted_convolution (ρ : ℝ) (n : ℕ) :
    ρ * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((catalan p.1 : ℝ) * ρ ^ p.1) * ((catalan p.2 : ℝ) * ρ ^ p.2)) =
        (catalan (n + 1) : ℝ) * ρ ^ (n + 1) := by
  have he : (catalan (n + 1) : ℝ) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (catalan p.1 : ℝ) * (catalan p.2 : ℝ) := by
    rw [catalan_succ']
    simp only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = ρ * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) * ρ ^ n) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hp', pow_add]
      ring
    _ = ρ * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (catalan p.1 : ℝ) * (catalan p.2 : ℝ)) * ρ ^ n) := by rw [Finset.sum_mul]
    _ = _ := by rw [← he, pow_succ]; ring

variable [Fintype ι]

theorem matchingCavityMoment_le_catalan (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (J : Finset ι) (i : ι) (n : ℕ) :
    matchingCavityMoment S ρ J i n ≤ (catalan n : ℝ) * ρ ^ n := by
  classical
  induction n using Nat.strong_induction_on generalizing J i with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases hi : i ∈ J
      · rw [matchingCavityMoment_succ S hsym ρ J i hi n]
        apply le_trans ?_ (le_of_eq (catalan_weighted_convolution ρ n))
        apply mul_le_mul_of_nonneg_left _ hρ
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hw : (∑ j ∈ J.erase i, S i j * matchingCavityMoment S ρ (J.erase i) j p.2) ≤
            (catalan p.2 : ℝ) * ρ ^ p.2 := by
          calc
            _ ≤ ∑ j ∈ J.erase i, S i j * ((catalan p.2 : ℝ) * ρ ^ p.2) := by
              apply Finset.sum_le_sum
              intro j hj
              exact mul_le_mul_of_nonneg_left (ih p.2 (by omega) (J.erase i) j) (hS i j)
            _ = (∑ j ∈ J.erase i, S i j) * ((catalan p.2 : ℝ) * ρ ^ p.2) :=
              (Finset.sum_mul _ _ _).symm
            _ ≤ _ := by
              have hh := mul_le_mul_of_nonneg_right (profile_subsum_le_one S hS hrow i (J.erase i))
                (show 0 ≤ (catalan p.2 : ℝ) * ρ ^ p.2 by positivity)
              simpa only [one_mul] using! hh
        exact mul_le_mul (ih p.1 (by omega) J i) hw
          (Finset.sum_nonneg (fun j hj => mul_nonneg (hS i j)
            (matchingCavityMoment_nonneg S hS hsym ρ hρ (J.erase i) j p.2)))
          (by positivity)
      · rw [matchingCavityMoment_of_not_mem S ρ J hi]
        simp only [Nat.succ_ne_zero]
        positivity

end EllipticLaw
