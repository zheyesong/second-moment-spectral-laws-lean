module

public import EllipticLaw.Section4.BetheDiagonalMerge

/-! # Completing a balanced edge trial to a supported doubly stochastic matrix -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def completedEdgeTrial (x : Profile ι) (i j : ι) : ℝ :=
  x i j + if i = j then (1 - ∑ k, x i k) else 0

theorem completedEdgeTrial_nonneg {S x : Profile ι} (hx : AdmissibleEdgeProfile S x) (i j : ι) :
    0 ≤ completedEdgeTrial x i j := by
  unfold completedEdgeTrial
  apply add_nonneg (hx.nonneg i j)
  split_ifs
  · exact sub_nonneg.mpr (hx.row_le_one i)
  · exact le_rfl

theorem completedEdgeTrial_row {S x : Profile ι} (hx : AdmissibleEdgeProfile S x) (i : ι) :
    (∑ j, completedEdgeTrial x i j) = 1 := by
  simp only [completedEdgeTrial, Finset.sum_add_distrib]
  simp

theorem completedEdgeTrial_column {S x : Profile ι} (hx : AdmissibleEdgeProfile S x) (j : ι) :
    (∑ i, completedEdgeTrial x i j) = 1 := by
  simp only [completedEdgeTrial, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hx.balanced j]
  ring

theorem completedEdgeTrial_le_one {S x : Profile ι} (hx : AdmissibleEdgeProfile S x) (i j : ι) :
    completedEdgeTrial x i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => completedEdgeTrial_nonneg hx i k) (Finset.mem_univ j)).trans_eq
    (completedEdgeTrial_row hx i)

theorem completedEdgeTrial_supported {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (i j : ι)
    (hij : activityMatrix S q i j = 0) : completedEdgeTrial x i j = 0 := by
  by_cases he : i = j
  · subst j
    have hh : activityMatrix S q i i = S i i + q i := by simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq]
    rw [hh] at hij
    linarith [hS i i, hq i]
  · have hh : S i j = 0 := by
      simpa only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne q he, add_zero] using! hij
    simp only [completedEdgeTrial, if_neg he, hx.supported i j hh, add_zero]

end EllipticLaw.Section4
