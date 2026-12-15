module

public import EllipticLaw.Section4.AlternatingRowKernel
public import EllipticLaw.Section4.BoundedRowMatrixPowers

/-! # Total short-cycle activity of the actual row-to-row kernel -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem alternatingRowKernel_trace_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (hcol : ∀ j, ∑ i, T i j ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hoff : ∀ i j, i ≠ j → T i j ≤ ε) (k : ℕ) :
    Matrix.trace (alternatingRowKernel T ^ (k + 1)) ≤ Fintype.card ι * (2 * ε) * 2 ^ k :=
  trace_pow_le_bounded_row _ (alternatingRowKernel_nonneg T hT) (by norm_num) (by positivity)
    (alternatingRowKernel_row_sum_le_two T hT hrow hcol)
    (alternatingRowKernel_entry_bound T hT hrow hε hoff) k

theorem alternating_cycle_activity_by_length (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (hcol : ∀ j, ∑ i, T i j ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hoff : ∀ i j, i ≠ j → T i j ≤ ε) (k : ℕ) :
    (∑ c ∈ cyclesOfLength k, permutationActivity (alternatingRowKernel T) c.support c) ≤
      Fintype.card ι * (2 * ε) * 2 ^ k := by
  by_cases hk : k = 0
  · subst k
    rw [cyclesOfLength_zero, Finset.sum_empty]
    positivity
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    apply (sum_filtered_cycle_activity_le_trace _ (alternatingRowKernel_nonneg T hT) (by omega)).trans
    apply (alternatingRowKernel_trace_bound T hT hrow hcol hε hoff j).trans
    rw [pow_succ]
    have hh : 0 ≤ (Fintype.card ι : ℝ) * (2 * ε) * 2 ^ j := by positivity
    nlinarith

theorem short_alternating_cycle_activity_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (hcol : ∀ j, ∑ i, T i j ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hoff : ∀ i j, i ≠ j → T i j ≤ ε) (L : ℕ) :
    (∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c) ≤
      Fintype.card ι * (2 * ε) * 2 ^ L := by
  have he := short_cycle_activity_by_length (alternatingRowKernel T) (fun _ => (1 : ℝ)) L
  simp only [one_mul] at he
  rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.range L, (Fintype.card ι : ℝ) * (2 * ε) * 2 ^ j :=
      Finset.sum_le_sum (fun j _ => alternating_cycle_activity_by_length T hT hrow hcol hε hoff j)
    _ = (Fintype.card ι : ℝ) * (2 * ε) * ∑ j ∈ Finset.range L, (2 : ℝ) ^ j :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_two_powers_le L) (by positivity)

end EllipticLaw.Section4
