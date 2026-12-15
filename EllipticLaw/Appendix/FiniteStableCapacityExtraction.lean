module

public import EllipticLaw.Appendix.FiniteNegativeRootCapacity
public import EllipticLaw.Appendix.StableCapacityExtraction

/-! # Finite-degree stable coefficient extraction and the factorial constant -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem positive_linear_capacity_exact {p : MvPolynomial (Fin 1) ℝ}
    (hp : PositiveHomogeneous p 1) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin 1 → ℝ, (∀ i, 0 < x i) → C * ∏ i, x i ≤ MvPolynomial.eval x p) :
    C ≤ MvPolynomial.eval (fun i : Fin 0 => Fin.elim0 i) (firstCoefficient p) := by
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
  rw [hcoeff, realFirstSpecialization_derivative_zero] at hlow
  exact hlow

theorem stable_firstCoefficient_finite_capacity {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : PositiveHomogeneous p (n + 1))
    (hst : StrongUpperStable p) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ MvPolynomial.eval x p)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (C * ((n : ℝ) / (n + 1)) ^ n) * ∏ i, x i ≤ MvPolynomial.eval x (firstCoefficient p) := by
  cases n with
  | zero =>
    have heq : x = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    subst x
    simpa using positive_linear_capacity_exact hp C hC hcap
  | succ n =>
    rw [← realFirstSpecialization_derivative_zero]
    rw [mul_right_comm C _ (∏ i, x i)]
    apply polynomial_negative_roots_finite_capacity (by omega) (realFirstSpecialization p x)
      (hst.real_specialization_splits x) (hp.real_specialization_natDegree x)
      (hst.real_specialization_roots_neg hp x hx) (hp.real_specialization_zero_pos x hx)
    · rw [realFirstSpecialization_derivative_zero]
      exact hp.firstCoefficient.eval_pos x hx
    · intro t ht
      have hh := hcap (Fin.cons t x) (fun i => Fin.cases ht hx i)
      rw [← realFirstSpecialization_eval] at hh
      simpa [Fin.prod_univ_succ, mul_assoc, mul_comm, mul_left_comm] using hh

def finiteCapacityFactor : ℕ → ℝ
  | 0 => 1
  | n + 1 => finiteCapacityFactor n * ((n : ℝ) / (n + 1)) ^ n

theorem finiteCapacityFactor_nonneg (n : ℕ) : 0 ≤ finiteCapacityFactor n := by
  induction n with
  | zero => norm_num [finiteCapacityFactor]
  | succ n ih => exact mul_nonneg ih (by positivity)

theorem finiteCapacityFactor_eq_factorial (n : ℕ) :
    finiteCapacityFactor n = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  induction n with
  | zero => norm_num [finiteCapacityFactor]
  | succ n ih =>
    rw [finiteCapacityFactor, ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ, div_pow]
    have hp : (n : ℝ) ^ n ≠ 0 := by
      cases n with
      | zero => norm_num
      | succ n => positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

theorem stable_finite_capacity_coefficient_lower (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : PositiveHomogeneous p n) (hst : StrongUpperStable p)
    (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → C * ∏ i, x i ≤ MvPolynomial.eval x p) :
    C * finiteCapacityFactor n ≤ p.coeff (unitMultiIndex n) := by
  induction n generalizing C with
  | zero =>
    have hh := hcap (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    rw [p.eq_C_of_isEmpty, MvPolynomial.eval_C] at hh
    simpa [finiteCapacityFactor] using hh
  | succ n ih =>
    have hh := ih (firstCoefficient p) hp.firstCoefficient (hst.firstCoefficient hp)
      (C * ((n : ℝ) / (n + 1)) ^ n) (mul_nonneg hC (by positivity))
      (stable_firstCoefficient_finite_capacity hp hst C hC hcap)
    rw [firstCoefficient, MvPolynomial.finSuccEquiv_coeff_coeff, unitMultiIndex_cons] at hh
    simpa only [finiteCapacityFactor, mul_assoc, mul_left_comm, mul_comm] using hh

theorem stable_factorial_capacity_coefficient_lower (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : PositiveHomogeneous p n) (hst : StrongUpperStable p)
    (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → C * ∏ i, x i ≤ MvPolynomial.eval x p) :
    C * ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤ p.coeff (unitMultiIndex n) := by
  simpa only [finiteCapacityFactor_eq_factorial] using stable_finite_capacity_coefficient_lower n p hp hst C hC hcap

theorem capacity_step_ge_exp_neg_one (n : ℕ) :
    Real.exp (-1) ≤ ((n : ℝ) / (n + 1)) ^ n := by
  by_cases hn : n = 0
  · subst n
    norm_num only [Nat.cast_zero, pow_zero]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr : 0 < (n : ℝ) / (n + 1) := by positivity
    have hh := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hnR.le
    have he : (n : ℝ) * (1 - ((n : ℝ) / (n + 1))⁻¹) = -1 := by
      field_simp
      <;> ring
    rw [he] at hh
    have he := Real.exp_le_exp.mpr hh
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr]
    simpa only [mul_comm] using he

theorem finiteCapacityFactor_ge_exp_neg (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ finiteCapacityFactor n := by
  induction n with
  | zero => norm_num [finiteCapacityFactor]
  | succ n ih =>
    rw [finiteCapacityFactor]
    calc
      _ = Real.exp (-(n : ℝ)) * Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ _ := mul_le_mul ih (capacity_step_ge_exp_neg_one n)
        (Real.exp_pos _).le (finiteCapacityFactor_nonneg n)

theorem factorial_capacity_constant_ge_exp_neg (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (n.factorial : ℝ) / (n : ℝ) ^ n := by
  simpa only [finiteCapacityFactor_eq_factorial] using finiteCapacityFactor_ge_exp_neg n

end EllipticLaw
