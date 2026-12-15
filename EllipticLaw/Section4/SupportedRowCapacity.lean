module

public import EllipticLaw.Appendix.EntropyCapacityBound

/-! # Weighted AM–GM with a supported stochastic trial row -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

/-- Zero entries of the matrix are allowed when the trial row gives them zero mass. -/
theorem supported_row_entropy_capacity {ι : Type*} [Fintype ι]
    (a q x : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (hq : ∀ j, 0 ≤ q j)
    (hSupport : ∀ j, a j = 0 → q j = 0) (hsum : ∑ j, q j = 1) (hx : ∀ j, 0 < x j) :
    Real.exp ((∑ j, q j * Real.log (a j/q j)) + ∑ j, q j * Real.log (x j)) ≤
      ∑ j, a j * x j := by
  classical
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := q)
    (p := fun j => Real.log (a j/q j)+Real.log (x j))
    (fun j _ => hq j) hsum (fun j _ => Set.mem_univ _)
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib] at hJ
  apply hJ.trans
  apply Finset.sum_le_sum
  intro j _
  by_cases he : q j = 0
  · simp only [he, zero_mul]
    exact mul_nonneg (ha j) (hx j).le
  · have hqpos : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm he)
    have hapos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm (fun h => he (hSupport j h)))
    rw [Real.exp_add, Real.exp_log (div_pos hapos hqpos), Real.exp_log (hx j)]
    exact le_of_eq (by field_simp)

end EllipticLaw.Section4
