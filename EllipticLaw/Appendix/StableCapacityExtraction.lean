module

public import EllipticLaw.Appendix.NegativeRootCapacity

/-! # Iterated stable coefficient extraction

A positive homogeneous stable polynomial in `n` variables dominates its
capacity lower bound by `exp (-n)` in the coefficient of the square-free
monomial containing every variable.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def unitMultiIndex (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp] theorem unitMultiIndex_apply (n : ℕ) (i : Fin n) : unitMultiIndex n i = 1 := rfl

theorem unitMultiIndex_cons (n : ℕ) : (unitMultiIndex n).cons 1 = unitMultiIndex (n+1) := by
  ext i
  exact Fin.cases (by simp) (fun j => by simp) i

@[simp] theorem unitMultiIndex_zero : unitMultiIndex 0 = 0 := Subsingleton.elim _ _

theorem PositiveHomogeneous.real_specialization_natDegree {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : PositiveHomogeneous p (n+1))
    (x : Fin n → ℝ) : (realFirstSpecialization p x).natDegree = n+1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · calc
      (realFirstSpecialization p x).natDegree ≤ (MvPolynomial.finSuccEquiv ℝ n p).natDegree :=
        Polynomial.natDegree_map_le
      _ = p.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv p
      _ ≤ p.totalDegree := MvPolynomial.degreeOf_le_totalDegree p 0
      _ = n+1 := hp.homogeneous.totalDegree hp.ne_zero
  · obtain ⟨a, ha, heq⟩ := hp.top_coefficient
    simp only [realFirstSpecialization, Polynomial.coeff_map, heq, MvPolynomial.eval_C]
    exact ha.ne'

theorem realFirstSpecialization_derivative_zero {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) ℝ) (x : Fin n → ℝ) :
    (realFirstSpecialization p x).derivative.eval 0 =
      MvPolynomial.eval x (firstCoefficient p) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp [realFirstSpecialization, firstCoefficient]

theorem PositiveHomogeneous.eval_pos {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : PositiveHomogeneous p n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x p := by
  cases n with
  | zero =>
    rw [p.eq_C_of_isEmpty, MvPolynomial.eval_C]
    exact hp.coeff_pos 0 (by simp)
  | succ n => exact hp.eval_pos_of_coordinate x (fun i => (hx i).le) 0 (hx 0)

theorem positive_linear_capacity {p : MvPolynomial (Fin 1) ℝ}
    (hp : PositiveHomogeneous p 1) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin 1 → ℝ, (∀ i, 0 < x i) → C * ∏ i, x i ≤ MvPolynomial.eval x p) :
    C*Real.exp (-1) ≤ MvPolynomial.eval (fun i : Fin 0 => Fin.elim0 i) (firstCoefficient p) := by
  let x : Fin 0 → ℝ := fun i => Fin.elim0 i
  let P := realFirstSpecialization p x
  have hd : P.natDegree = 1 := hp.real_specialization_natDegree x
  have hzero : P.coeff 0 = 0 := by
    simp only [P, realFirstSpecialization, Polynomial.coeff_map]
    rw [((MvPolynomial.finSuccEquiv ℝ 0 p).coeff 0).eq_C_of_isEmpty, MvPolynomial.eval_C,
      MvPolynomial.finSuccEquiv_coeff_coeff]
    apply hp.homogeneous.coeff_eq_zero
    simp [finsupp_degree_cons]
  have hcoeff : P.eval 1 = P.derivative.eval 0 := by
    rw [Polynomial.eval_eq_sum_range, hd]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [Finset.sum_range_succ, hzero]
  have hlow : C ≤ P.eval 1 := by
    have hh := hcap (Fin.cons 1 x) (fun i => Fin.cases zero_lt_one (fun j => Fin.elim0 j) i)
    simpa [← realFirstSpecialization_eval] using hh
  have he : Real.exp (-1) ≤ 1 := by simpa using (Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0))
  have hle := (mul_le_mul_of_nonneg_left he hC).trans (by simpa using hlow)
  rw [hcoeff, realFirstSpecialization_derivative_zero] at hle
  exact hle

theorem stable_firstCoefficient_capacity {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : PositiveHomogeneous p (n+1))
    (hst : StrongUpperStable p) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin (n+1) → ℝ, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ MvPolynomial.eval x p)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (C*Real.exp (-1)) * ∏ i, x i ≤ MvPolynomial.eval x (firstCoefficient p) := by
  cases n with
  | zero =>
    have heq : x = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    subst x
    simpa using positive_linear_capacity hp C hC hcap
  | succ n =>
    rw [← realFirstSpecialization_derivative_zero]
    rw [mul_right_comm C (Real.exp (-1)) (∏ i, x i)]
    apply polynomial_negative_roots_capacity (realFirstSpecialization p x)
      (hst.real_specialization_splits x)
      (hst.real_specialization_roots_neg hp x hx)
      (hp.real_specialization_zero_pos x hx)
    · rw [realFirstSpecialization_derivative_zero]
      exact hp.firstCoefficient.eval_pos x hx
    · intro t ht
      have hh := hcap (Fin.cons t x) (fun i => Fin.cases ht hx i)
      rw [← realFirstSpecialization_eval] at hh
      simpa [Fin.prod_univ_succ, mul_assoc, mul_comm, mul_left_comm] using hh

theorem stable_capacity_coefficient_lower (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : PositiveHomogeneous p n) (hst : StrongUpperStable p)
    (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ MvPolynomial.eval x p) :
    C * Real.exp (-(n:ℝ)) ≤ p.coeff (unitMultiIndex n) := by
  induction n generalizing C with
  | zero =>
    have hh := hcap (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    rw [p.eq_C_of_isEmpty, MvPolynomial.eval_C] at hh
    simpa using hh
  | succ n ih =>
    have hh := ih (firstCoefficient p) hp.firstCoefficient
      (hst.firstCoefficient hp) (C*Real.exp (-1))
      (mul_nonneg hC (Real.exp_pos _).le)
      (stable_firstCoefficient_capacity hp hst C hC hcap)
    rw [firstCoefficient, MvPolynomial.finSuccEquiv_coeff_coeff,
      unitMultiIndex_cons] at hh
    convert hh using 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

end EllipticLaw
