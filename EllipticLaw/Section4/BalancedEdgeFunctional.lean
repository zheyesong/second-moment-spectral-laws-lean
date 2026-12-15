module

public import EllipticLaw.Section4.ActiveMarginalEntropy
public import EllipticLaw.Section4.SupportedLogSum

/-! # Admissible balanced edge profiles and the finite functional in (4.9) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure AdmissibleEdgeProfile (S x : Profile ι) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  supported : ∀ i j, S i j = 0 → x i j = 0
  balanced : ∀ i, (∑ j, x i j) = ∑ j, x j i
  row_le_one : ∀ i, (∑ j, x i j) ≤ 1

def edgeVariationalFunctional (S : Profile ι) (q : ι → ℝ) (x : Profile ι) : ℝ :=
  (∑ i, ∑ j, x i j * Real.log (S i j)) +
    (∑ i, (1 - ∑ j, x i j) * Real.log (q i)) + activeEdgeEntropy x

theorem AdmissibleEdgeProfile.row_nonneg {S x : Profile ι} (hx : AdmissibleEdgeProfile S x) (i : ι) :
    0 ≤ ∑ j, x i j := Finset.sum_nonneg (fun j _ => hx.nonneg i j)

theorem AdmissibleEdgeProfile.zero (S : Profile ι) : AdmissibleEdgeProfile S (fun _ _ => 0) where
  nonneg := fun _ _ => le_rfl
  supported := fun _ _ _ => rfl
  balanced := fun _ => rfl
  row_le_one := fun _ => by simp only [Finset.sum_const_zero, zero_le_one]

theorem balanced_gauge_cancellation (x : Profile ι)
    (hb : ∀ i, (∑ j, x i j) = ∑ j, x j i) (f : ι → ℝ) :
    (∑ i, ∑ j, x i j * (f j - f i)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hc : (∑ i, ∑ j, x i j * f j) = ∑ i, (∑ j, x i j) * f i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← hb i]
  have hr : (∑ i, ∑ j, x i j * f i) = ∑ i, (∑ j, x i j) * f i := by
    simp only [Finset.sum_mul]
  rw [hc, hr, sub_self]

theorem balanced_edge_log_gauge {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, ∑ j, x i j * Real.log (S i j * v j / v i)) =
      ∑ i, ∑ j, x i j * Real.log (S i j) := by
  have ht (i j : ι) : x i j * Real.log (S i j * v j / v i) =
      x i j * Real.log (S i j) + x i j * (Real.log (v j) - Real.log (v i)) := by
    by_cases hz : x i j = 0
    · simp only [hz, zero_mul, add_zero]
    · have hs : S i j ≠ 0 := fun hs => hz (hx.supported i j hs)
      rw [Real.log_div (mul_ne_zero hs (hv j).ne') (hv i).ne', Real.log_mul hs (hv j).ne']
      ring
  simp_rw [ht, Finset.sum_add_distrib]
  rw [balanced_gauge_cancellation x hx.balanced, add_zero]

theorem edgeVariationalFunctional_row_formula (S x : Profile ι) (q : ι → ℝ) :
    edgeVariationalFunctional S q x =
      ∑ i, ((∑ j, x i j * Real.log (S i j)) - (∑ j, x i j * Real.log (x i j)) +
        (∑ j, x i j) * Real.log (∑ j, x i j) +
        (1 - ∑ j, x i j) * (Real.log (q i) - Real.log (1 - ∑ j, x i j)) - ∑ j, x i j) := by
  simp only [edgeVariationalFunctional, activeEdgeEntropy, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem edgeVariationalFunctional_zero (S : Profile ι) (q : ι → ℝ) :
    edgeVariationalFunctional S q (fun _ _ => 0) = ∑ i, Real.log (q i) := by
  simp only [edgeVariationalFunctional, activeEdgeEntropy, zero_mul, Finset.sum_const_zero,
    sub_zero, one_mul, Real.log_one, mul_zero, neg_zero, zero_add, add_zero]

end EllipticLaw.Section4
