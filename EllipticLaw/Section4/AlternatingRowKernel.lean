module

public import EllipticLaw.Section4.PermanentBounds
public import EllipticLaw.Appendix.RootedCycleTraceBounds

/-! # The row-to-row kernel for alternating cycles -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def alternatingRowKernel (T : Profile ι) : Profile ι :=
  fun i j => if i = j then 0 else ∑ a, T i a * T j a

theorem alternatingRowKernel_nonneg (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j) :
    ∀ i j, 0 ≤ alternatingRowKernel T i j := by
  intro i j
  unfold alternatingRowKernel
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hT i a) (hT j a))

theorem alternatingRowKernel_symmetric (T : Profile ι) (i j : ι) :
    alternatingRowKernel T i j = alternatingRowKernel T j i := by
  simp only [alternatingRowKernel, eq_comm, mul_comm]

theorem row_substochastic_entry_le_one (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (i j : ι) : T i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => hT i k) (Finset.mem_univ j)).trans (hrow i)

theorem alternatingRowKernel_row_sum_le_two (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (hcol : ∀ j, ∑ i, T i j ≤ 2) (i : ι) :
    (∑ j, alternatingRowKernel T i j) ≤ 2 := by
  calc
    _ ≤ ∑ j, ∑ a, T i a * T j a := by
      apply Finset.sum_le_sum
      intro j _
      unfold alternatingRowKernel
      split_ifs
      · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hT i a) (hT j a))
      · exact le_rfl
    _ = ∑ a, T i a * ∑ j, T j a := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ a, T i a * 2 := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcol a) (hT i a))
    _ ≤ 2 := by rw [← Finset.sum_mul]; nlinarith [hrow i]

theorem alternatingRowKernel_entry_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ i j, i ≠ j → T i j ≤ ε) (i j : ι) :
    alternatingRowKernel T i j ≤ 2 * ε := by
  by_cases hij : i = j
  · simp only [alternatingRowKernel, hij, ite_true]
    positivity
  · rw [alternatingRowKernel, if_neg hij]
    calc
      _ ≤ ∑ a, (ε * T j a + if a = i then ε * T i i else 0) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases hai : a = i
        · subst a
          have hh := mul_le_mul_of_nonneg_left (hoff j i (Ne.symm hij)) (hT i i)
          simp only [ite_true]
          nlinarith [mul_nonneg hε (hT j i)]
        · simp only [hai, ite_false, add_zero]
          exact mul_le_mul_of_nonneg_right (hoff i a (Ne.symm hai)) (hT j a)
      _ = ε * (∑ a, T j a) + ε * T i i := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ε := by
        nlinarith [mul_le_mul_of_nonneg_left (hrow j) hε,
          mul_le_mul_of_nonneg_left (row_substochastic_entry_le_one T hT hrow i i) hε]

end EllipticLaw.Section4
