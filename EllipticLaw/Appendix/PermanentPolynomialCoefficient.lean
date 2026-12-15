module

public import EllipticLaw.Appendix.PositiveLinearProducts
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # The permanent as a square-free polynomial coefficient -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def assignmentMultiIndex {m n : ℕ} (f : Fin m → Fin n) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (f i) 1

theorem matrixProductPolynomial_expansion {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    matrixProductPolynomial A = ∑ f : Fin m → Fin n,
      MvPolynomial.monomial (assignmentMultiIndex f) (∏ i, A i (f i)) := by
  unfold matrixProductPolynomial positiveLinearForm
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [assignmentMultiIndex, MvPolynomial.monomial_sum_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hh := MvPolynomial.C_mul_monomial
    (a := A i (f i)) (a' := (1:ℝ)) (s := Finsupp.single (f i) 1)
  rw [← MvPolynomial.X_pow_eq_monomial, pow_one, mul_one] at hh
  exact hh

theorem assignmentMultiIndex_eq_unit_iff {n : ℕ} (f : Fin n → Fin n) :
    assignmentMultiIndex f = unitMultiIndex n ↔ Function.Bijective f := by
  constructor
  · intro h
    have hs : Function.Surjective f := by
      intro j
      by_contra hn
      push_neg at hn
      have hh := congrArg (fun d : Fin n →₀ ℕ => d j) h
      simp only [assignmentMultiIndex, Finsupp.finset_sum_apply, unitMultiIndex_apply] at hh
      have hz : (∑ i, (Finsupp.single (f i) 1 : Fin n →₀ ℕ) j) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [Finsupp.single_apply, hn i, (hn i).symm]
      omega
    exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, rfl⟩
  · intro hf
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hf
    have he : assignmentMultiIndex f = ∑ j : Fin n, Finsupp.single j 1 := by
      exact Equiv.sum_comp e (fun j => Finsupp.single j 1)
    rw [he]
    ext j
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

def permutationFunctionEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃
    {f : Fin n → Fin n // Function.Bijective f} where
  toFun e := ⟨e, e.bijective⟩
  invFun f := Equiv.ofBijective f.val f.property
  left_inv e := by ext i; rfl
  right_inv f := by apply Subtype.ext; rfl

theorem matrixProductPolynomial_unit_coefficient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (matrixProductPolynomial A).coeff (unitMultiIndex n) = Matrix.permanent A := by
  classical
  rw [matrixProductPolynomial_expansion, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  simp_rw [assignmentMultiIndex_eq_unit_iff]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := Function.Bijective)
    (Finset.univ.filter Function.Bijective)
    (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  have he := Fintype.sum_equiv (permutationFunctionEquiv n)
    (fun e : Equiv.Perm (Fin n) => ∏ i, A i (e i))
    (fun f : {f : Fin n → Fin n // Function.Bijective f} => ∏ i, A i (f.val i)) (fun _ => rfl)
  rw [← he]
  exact Matrix.permanent_transpose A

theorem matrix_permanent_capacity_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ ∏ i, ∑ j, A i j * x j) :
    C * Real.exp (-(n:ℝ)) ≤ Matrix.permanent A := by
  rw [← matrixProductPolynomial_unit_coefficient]
  apply stable_capacity_coefficient_lower n (matrixProductPolynomial A)
    (matrixProductPolynomial_positive A hA) (matrixProductPolynomial_stable A hA) C hC
  intro x hx
  simpa [matrixProductPolynomial, positiveLinearForm, MvPolynomial.eval_prod] using hcap x hx

end EllipticLaw
