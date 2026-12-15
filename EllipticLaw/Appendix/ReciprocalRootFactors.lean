module

public import EllipticLaw.Appendix.MatchingReciprocal

/-! # Reciprocal root factorizations and marked root cofactors

These finite polynomial identities retain multiplicities and allow formal
vertex-deletion series to be identified with actual root moments.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def polynomialReflectAddHom (N : ℕ) : Polynomial ℂ →+ Polynomial ℂ where
  toFun := Polynomial.reflect N
  map_zero' := Polynomial.reflect_zero
  map_add' p q := Polynomial.reflect_add p q N

theorem polynomial_reverse_multiset_prod (s : Multiset (Polynomial ℂ)) :
    s.prod.reverse = (s.map Polynomial.reverse).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    change (Polynomial.C (1 : ℂ)).reverse = Polynomial.C 1
    exact Polynomial.reverse_C 1
  | @cons p s ih =>
    rw [Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]

theorem polynomial_reverse_X_sub_C (w : ℂ) : (X - C w).reverse = 1 - C w * X := by
  simp only [Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.reflect_sub,
    Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one]

def rootFactorPolynomial (s : Multiset ℂ) : Polynomial ℂ := (s.map (fun w => X - C w)).prod

def reciprocalRootFactorPolynomial (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map (fun w => 1 - C w * X)).prod

theorem rootFactorPolynomial_natDegree (s : Multiset ℂ) : (rootFactorPolynomial s).natDegree = s.card :=
  Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s

theorem rootFactorPolynomial_reverse (s : Multiset ℂ) :
    (rootFactorPolynomial s).reverse = reciprocalRootFactorPolynomial s := by
  rw [rootFactorPolynomial, polynomial_reverse_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, polynomial_reverse_X_sub_C,
    reciprocalRootFactorPolynomial]

@[simp] theorem reciprocalRootFactorPolynomial_constantCoeff (s : Multiset ℂ) :
    (reciprocalRootFactorPolynomial s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [reciprocalRootFactorPolynomial]
  | @cons w s ih =>
    simp only [reciprocalRootFactorPolynomial, Multiset.map_cons, Multiset.prod_cons] at *
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.mul_coeff_zero, Polynomial.coeff_C, Polynomial.coeff_X_zero, mul_zero,
      sub_zero, ih, ite_true, one_mul]

theorem reciprocalRootFactorPolynomial_delete {s : Multiset ℂ} {w : ℂ} (hw : w ∈ s) :
    reciprocalRootFactorPolynomial s = (1 - C w * X) * reciprocalRootFactorPolynomial (s.erase w) := by
  unfold reciprocalRootFactorPolynomial
  exact (Multiset.prod_map_erase (f := fun w : ℂ => 1 - C w * X) hw).symm

variable {ι : Type*} [LinearOrder ι]

theorem matchingReciprocalPolynomial_root_factorization (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    matchingReciprocalPolynomial S τ J =
      reciprocalRootFactorPolynomial (matchingPolynomial S τ J).roots := by
  rw [matchingReciprocalPolynomial_eq_reverse]
  have hh := (IsAlgClosed.splits (matchingPolynomial S τ J)).eq_prod_roots_of_monic
    (matchingPolynomial_monic S τ J)
  conv_lhs => rw [hh]
  exact rootFactorPolynomial_reverse _

theorem matchingPolynomial_derivative_root_cofactors (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).derivative =
      ((matchingPolynomial S τ J).roots.map
        (fun w => rootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w))).sum := by
  classical
  have hh := (IsAlgClosed.splits (matchingPolynomial S τ J)).eq_prod_roots_of_monic
    (matchingPolynomial_monic S τ J)
  conv_lhs => rw [hh]
  rw [Polynomial.derivative_prod]
  simp only [Polynomial.derivative_X_sub_C, mul_one, rootFactorPolynomial]

end EllipticLaw
