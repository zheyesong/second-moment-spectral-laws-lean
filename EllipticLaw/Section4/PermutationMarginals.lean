module

public import EllipticLaw.Section4.FiniteEntropy

/-! # Balanced active edge marginals for arbitrary laws on permutations -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def edgeMarginal (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) : ℝ :=
  ∑ σ, if σ i = j then P.mass σ else 0

theorem edgeMarginal_nonneg (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    0 ≤ edgeMarginal P i j :=
  Finset.sum_nonneg (fun σ _ => by split_ifs; exact P.nonneg σ; exact le_rfl)

theorem edgeMarginal_row_sum (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    (∑ j, edgeMarginal P i j) = 1 := by
  unfold edgeMarginal
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact P.total

theorem edgeMarginal_column_sum (P : FiniteLaw (Equiv.Perm ι)) (j : ι) :
    (∑ i, edgeMarginal P i j) = 1 := by
  unfold edgeMarginal
  rw [Finset.sum_comm]
  simp only [Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact P.total

theorem edgeMarginal_le_one (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    edgeMarginal P i j ≤ 1 := by
  have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => edgeMarginal_nonneg P i j) (Finset.mem_univ j)
  rwa [edgeMarginal_row_sum] at hh

def activityProbability (P : FiniteLaw (Equiv.Perm ι)) (i : ι) : ℝ := 1 - edgeMarginal P i i

def activeEdgeMarginal (P : FiniteLaw (Equiv.Perm ι)) : Profile ι :=
  fun i j => if i = j then 0 else edgeMarginal P i j

theorem activityProbability_mem_unit (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    0 ≤ activityProbability P i ∧ activityProbability P i ≤ 1 := by
  have hl := edgeMarginal_nonneg P i i
  have hu := edgeMarginal_le_one P i i
  unfold activityProbability
  constructor <;> linarith

theorem activeEdgeMarginal_nonneg (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    0 ≤ activeEdgeMarginal P i j := by
  unfold activeEdgeMarginal
  split_ifs
  · exact le_rfl
  · exact edgeMarginal_nonneg P i j

@[simp] theorem activeEdgeMarginal_diagonal (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    activeEdgeMarginal P i i = 0 := by simp [activeEdgeMarginal]

theorem activeEdgeMarginal_eq_sub_diagonal (P : FiniteLaw (Equiv.Perm ι)) :
    activeEdgeMarginal P = Matrix.of (edgeMarginal P) - Matrix.diagonal (fun i => edgeMarginal P i i) := by
  ext i j
  by_cases hij : i = j <;> simp [activeEdgeMarginal, Matrix.diagonal_apply, Matrix.sub_apply, hij]

theorem activeEdgeMarginal_row_sum (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    (∑ j, activeEdgeMarginal P i j) = activityProbability P i := by
  rw [activeEdgeMarginal_eq_sub_diagonal]
  simp [Matrix.sub_apply, Finset.sum_sub_distrib, edgeMarginal_row_sum, Matrix.diagonal_apply, activityProbability]

theorem activeEdgeMarginal_column_sum (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    (∑ j, activeEdgeMarginal P j i) = activityProbability P i := by
  rw [activeEdgeMarginal_eq_sub_diagonal]
  simp [Matrix.sub_apply, Finset.sum_sub_distrib, edgeMarginal_column_sum, Matrix.diagonal_apply, activityProbability]

theorem activeEdgeMarginal_balanced (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    (∑ j, activeEdgeMarginal P i j) = ∑ j, activeEdgeMarginal P j i := by
  rw [activeEdgeMarginal_row_sum, activeEdgeMarginal_column_sum]

theorem permutationGibbsLaw_edge_zero (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) (i j : ι) (hij : A i j = 0) :
    edgeMarginal (permutationGibbsLaw A hA hZ) i j = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs with hσ
  · rw [permutationGibbsLaw_mass]
    have hw : permutationWeight A σ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rwa [hσ])
    rw [hw, zero_div]
  · rfl

end EllipticLaw.Section4
