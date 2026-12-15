module

public import EllipticLaw.Appendix.PermanentPolynomialCoefficient
public import EllipticLaw.Basic
public import Mathlib.Analysis.MeanInequalities

/-! # Stochastic trial matrices give capacity lower bounds -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def coarsePermanentEntropy {ι : Type*} [Fintype ι] (A Q : Profile ι) : ℝ :=
  (∑ i, ∑ j, Q i j * Real.log (A i j / Q i j)) - Fintype.card ι

theorem row_entropy_capacity {ι : Type*} [Fintype ι]
    (a q x : ι → ℝ) (ha : ∀ j, 0 < a j) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j = 1) (hx : ∀ j, 0 < x j) :
    Real.exp ((∑ j, q j * Real.log (a j/q j)) +
      ∑ j, q j * Real.log (x j)) ≤ ∑ j, a j*x j := by
  classical
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := q)
    (p := fun j => Real.log (a j/q j)+Real.log (x j))
    (fun j _ => hq j) hsum
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
      Set.mem_univ (Real.log (a j/q j)+Real.log (x j)))
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib] at hJ
  apply hJ.trans
  apply Finset.sum_le_sum
  intro j _
  by_cases he : q j = 0
  · simp only [he, zero_mul]
    exact (mul_pos (ha j) (hx j)).le
  · have hqpos : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm he)
    rw [Real.exp_add, Real.exp_log (div_pos (ha j) hqpos), Real.exp_log (hx j)]
    exact le_of_eq (by field_simp)

theorem stochastic_matrix_capacity {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 < A i j) (hQ : SymmetricStochastic Q)
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    Real.exp (∑ i, ∑ j, Q i j * Real.log (A i j/Q i j)) * ∏ j, x j ≤
      ∏ i, ∑ j, A i j * x j := by
  have hprod := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => (Real.exp_pos _).le)
    (fun i _ => row_entropy_capacity (A i) (Q i) x (hA i) (hQ.nonneg i) (hQ.row_sum i) hx)
  have hcol : (∑ i, ∑ j, Q i j * Real.log (x j)) = ∑ j, Real.log (x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hQ.col_sum j, one_mul]
  have he : (∏ i, Real.exp ((∑ j, Q i j*Real.log (A i j/Q i j)) +
      ∑ j, Q i j*Real.log (x j))) =
      Real.exp (∑ i, ∑ j, Q i j*Real.log (A i j/Q i j)) * ∏ j, x j := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, hcol, Real.exp_add, Real.exp_sum]
    congr 1
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun j _ => Real.exp_log (hx j))
  rw [he] at hprod
  exact hprod

theorem positive_matrix_coarse_permanent_lower {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 < A i j) (hQ : SymmetricStochastic Q) :
    coarsePermanentEntropy A Q ≤ Real.log (Matrix.permanent A) := by
  have hp := matrix_permanent_capacity_lower A hA
    (Real.exp (∑ i, ∑ j, Q i j*Real.log (A i j/Q i j))) (Real.exp_pos _).le
    (stochastic_matrix_capacity A Q hA hQ)
  have hleft : 0 < Real.exp (∑ i, ∑ j, Q i j*Real.log (A i j/Q i j)) *
      Real.exp (-(n:ℝ)) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog := Real.log_le_log hleft hp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  simpa [coarsePermanentEntropy, sub_eq_add_neg] using hlog

end EllipticLaw
