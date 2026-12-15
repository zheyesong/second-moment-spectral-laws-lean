module

public import EllipticLaw.Appendix.FiniteStableCapacityExtraction
public import EllipticLaw.Appendix.CoarsePermanentTheorem

/-! # The factorial permanent capacity bound and van der Waerden inequality -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem doubly_stochastic_matrix_capacity {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 < A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∑ j, Q i j = 1) (hcolsum : ∀ j, ∑ i, Q i j = 1)
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    Real.exp (∑ i, ∑ j, Q i j * Real.log (A i j/Q i j)) * ∏ j, x j ≤
      ∏ i, ∑ j, A i j * x j := by
  have hprod := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => (Real.exp_pos _).le)
    (fun i _ => row_entropy_capacity (A i) (Q i) x (hA i) (hQ i) (hrow i) hx)
  have hcol : (∑ i, ∑ j, Q i j * Real.log (x j)) = ∑ j, Real.log (x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hcolsum j, one_mul]
  have he : (∏ i, Real.exp ((∑ j, Q i j*Real.log (A i j/Q i j)) +
      ∑ j, Q i j*Real.log (x j))) =
      Real.exp (∑ i, ∑ j, Q i j*Real.log (A i j/Q i j)) * ∏ j, x j := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, hcol, Real.exp_add, Real.exp_sum]
    congr 1
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun j _ => Real.exp_log (hx j))
  rw [he] at hprod
  exact hprod

theorem matrix_permanent_factorial_capacity_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      C * ∏ i, x i ≤ ∏ i, ∑ j, A i j * x j) :
    C * ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤ Matrix.permanent A := by
  rw [← matrixProductPolynomial_unit_coefficient]
  apply stable_factorial_capacity_coefficient_lower n (matrixProductPolynomial A)
    (matrixProductPolynomial_positive A hA) (matrixProductPolynomial_stable A hA) C hC
  intro x hx
  simpa [matrixProductPolynomial, positiveLinearForm, MvPolynomial.eval_prod] using hcap x hx

theorem positive_matrix_factorial_permanent_lower {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 < A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∑ j, Q i j = 1) (hcol : ∀ j, ∑ i, Q i j = 1) :
    Real.exp (∑ i, ∑ j, Q i j * Real.log (A i j / Q i j)) *
      ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤ Matrix.permanent A :=
  matrix_permanent_factorial_capacity_lower A hA _ (Real.exp_pos _).le
    (doubly_stochastic_matrix_capacity A Q hA hQ hrow hcol)

theorem fin_supported_factorial_permanent_lower {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∑ j, Q i j = 1) (hcol : ∀ j, ∑ i, Q i j = 1)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) :
    Real.exp (∑ i, ∑ j, Q i j * Real.log (A i j / Q i j)) *
      ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤ Matrix.permanent A := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδ : Tendsto δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum : Tendsto
      (fun k => ∑ i, ∑ j, Q i j * Real.log ((positiveEntryRepair A (δ k)) i j / Q i j))
      atTop (nhds (∑ i, ∑ j, Q i j * Real.log (A i j / Q i j))) := by
    have hh := (coarsePermanentEntropy_repair_tendsto A Q hA hQ hsupp hδ).add_const (n : ℝ)
    simpa only [coarsePermanentEntropy, Fintype.card_fin, sub_add_cancel] using hh
  have hlow := hsum.rexp.mul_const ((n.factorial : ℝ) / (n : ℝ) ^ n)
  apply le_of_tendsto_of_tendsto hlow (permanent_positiveEntryRepair_tendsto A hδ)
  exact Filter.Eventually.of_forall (fun k => positive_matrix_factorial_permanent_lower
    (positiveEntryRepair A (δ k)) Q
    (fun i j => add_pos_of_nonneg_of_pos (hA i j) (by dsimp [δ]; positivity)) hQ hrow hcol)

theorem supported_factorial_permanent_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (A Q : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∑ j, Q i j = 1) (hcol : ∀ j, ∑ i, Q i j = 1)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) :
    Real.exp (∑ i, ∑ j, Q i j * Real.log (A i j / Q i j)) *
      (((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι) ≤
      Matrix.permanent A := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hr : ∀ i, ∑ j, Q (e i) (e j) = 1 := by intro i; rw [Equiv.sum_comp e, hrow]
  have hc : ∀ j, ∑ i, Q (e i) (e j) = 1 := by
    intro j
    exact (Equiv.sum_comp e (fun i : ι => Q i (e j))).trans (hcol (e j))
  have hh := fin_supported_factorial_permanent_lower
    (fun i j => A (e i) (e j)) (fun i j => Q (e i) (e j))
    (fun i j => hA _ _) (fun i j => hQ _ _) hr hc (fun i j => hsupp _ _)
  have he : (∑ i, ∑ j, Q (e i) (e j) * Real.log (A (e i) (e j) / Q (e i) (e j))) =
      ∑ i, ∑ j, Q i j * Real.log (A i j / Q i j) := by
    apply Fintype.sum_equiv e
    intro i
    exact Equiv.sum_comp e (fun j => Q (e i) j * Real.log (A (e i) j / Q (e i) j))
  rw [he, permanent_reindex_equiv A e] at hh
  exact hh

theorem doubly_stochastic_permanent_vanDerWaerden {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) :
    (((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι) ≤
      Matrix.permanent A := by
  have hh := supported_factorial_permanent_lower A A hA hA hrow hcol (fun _ _ h => h)
  have he : (∑ i, ∑ j, A i j * Real.log (A i j / A i j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : A i j = 0
    · simp only [hz, zero_mul]
    · rw [div_self hz, Real.log_one, mul_zero]
  simpa only [he, Real.exp_zero, one_mul] using hh

theorem constant_profile_permanent {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    Matrix.permanent (fun _ _ : ι => c) = ((Fintype.card ι).factorial : ℝ) * c ^ Fintype.card ι := by
  simp [Matrix.permanent, Fintype.card_perm]

theorem uniform_profile_permanent_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.permanent (fun _ _ : ι => (1 : ℝ) / Fintype.card ι) =
      ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  rw [constant_profile_permanent, div_pow]
  simp only [one_pow, mul_one_div]

end EllipticLaw
