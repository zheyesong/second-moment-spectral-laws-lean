module

public import EllipticLaw.Section4.CompletedEdgeTrial

/-! # The balanced edge functional is bounded by the completed Bethe functional -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def edgeRowEntropyExtra (x : Profile ι) (q : ι → ℝ) (i : ι) : ℝ :=
  (1 - ∑ j, x i j) * Real.log (q i / (1 - ∑ j, x i j)) +
    (∑ j, x i j) * Real.log (∑ j, x i j)

theorem edgeVariationalFunctional_ratio_formula {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    edgeVariationalFunctional S q x = (∑ i, ∑ j, x i j * Real.log (S i j / x i j)) +
      (∑ i, edgeRowEntropyExtra x q i) - ∑ i, ∑ j, x i j := by
  have hRat (i j : ι) := supported_weight_log_ratio (S i j) (x i j) (hx.supported i j)
  have hQ (i : ι) := supported_weight_log_ratio (q i) (1 - ∑ j, x i j)
    (fun h => ((ne_of_gt (hq i)) h).elim)
  rw [edgeVariationalFunctional_row_formula]
  unfold edgeRowEntropyExtra
  simp_rw [hRat, hQ]
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem edgeVariationalFunctional_le_completed_bethe {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    edgeVariationalFunctional S q x ≤ permanentEntropyFunctional (activityMatrix S q) (completedEdgeTrial x) := by
  have hEntry (i j : ι) : x i j * Real.log (S i j / x i j) - x i j +
      (if i = j then edgeRowEntropyExtra x q i else 0) ≤
        permanentEntropyEntry (activityMatrix S q i j) (completedEdgeTrial x i j) := by
    have hXr : x i j ≤ ∑ k, x i k :=
      Finset.single_le_sum (fun k _ => hx.nonneg i k) (Finset.mem_univ j)
    by_cases he : i = j
    · subst j
      have hh := permanentEntropyEntry_diagonal_lower (hS i i) (hq i) (hx.nonneg i i) hXr
        (hx.row_le_one i) (hx.supported i i)
      simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq, completedEdgeTrial, ite_true]
      unfold edgeRowEntropyExtra
      linarith
    · simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne q he,
        completedEdgeTrial, ite_false, if_neg he, add_zero]
      exact permanentEntropyEntry_offDiagonal_lower (hXr.trans (hx.row_le_one i))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEntry i j))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  rw [edgeVariationalFunctional_ratio_formula hx q hq]
  unfold permanentEntropyFunctional
  linarith

theorem zeroHeightDysonPotential_le_log_permanent_of_supported_bethe
    (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hBethe : ∀ P : Profile ι, (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∀ j, ∑ i, P i j = 1) → (∀ i j, activityMatrix S q i j = 0 → P i j = 0) →
      permanentEntropyFunctional (activityMatrix S q) P ≤ Real.log (Matrix.permanent (activityMatrix S q))) :
    zeroHeightDysonPotential S q hS hq ≤ Real.log (Matrix.permanent (activityMatrix S q)) := by
  obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
  calc
    _ = edgeVariationalFunctional S q x := he.symm
    _ ≤ permanentEntropyFunctional (activityMatrix S q) (completedEdgeTrial x) :=
      edgeVariationalFunctional_le_completed_bethe hx q hS hq
    _ ≤ _ := hBethe _ (completedEdgeTrial_nonneg hx) (completedEdgeTrial_row hx)
      (completedEdgeTrial_column hx) (completedEdgeTrial_supported hx q hS hq)

end EllipticLaw.Section4
