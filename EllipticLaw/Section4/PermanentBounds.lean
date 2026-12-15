module

public import EllipticLaw.Section4.SecondMoment

/-! # Finite permanent bounds and the pressure away from diagonal centers -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem permanent_nonneg (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ Matrix.permanent A := by
  apply Finset.sum_nonneg
  intro σ _
  exact Finset.prod_nonneg (fun i _ => hA (σ i) i)

theorem permanent_mono (A B : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : Matrix.permanent A ≤ Matrix.permanent B := by
  apply Finset.sum_le_sum
  intro σ _
  exact Finset.prod_le_prod₀ (fun i _ => hA (σ i) i) (fun i _ => hAB (σ i) i)

theorem permanent_le_product_row_sums (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.permanent A ≤ ∏ i, ∑ j, A i j := by
  classical
  let e : Equiv.Perm ι ↪ (ι → ι) := ⟨fun σ => σ, fun _ _ h => Equiv.ext (congrFun h)⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun f : ι → ι => ∏ i, A i (f i))
    (Finset.subset_univ (Finset.univ.map e))
    (fun f _ _ => Finset.prod_nonneg (fun i _ => hA i (f i)))
  rw [Finset.sum_map] at hh
  have hp : (∏ i, ∑ j, A i j) = ∑ f : ι → ι, ∏ i, A i (f i) := by
    simpa only [Fintype.piFinset_univ] using Finset.prod_univ_sum (fun _ : ι => Finset.univ) A
  rw [hp]
  have he : (∑ σ : Equiv.Perm ι, ∏ i, A i (σ i)) = Matrix.permanent A := by
    simpa only [Matrix.permanent, Matrix.transpose_apply] using! Matrix.permanent_transpose A
  change (∑ σ : Equiv.Perm ι, ∏ i, A i (σ i)) ≤ ∑ f : ι → ι, ∏ i, A i (f i) at hh
  rwa [he] at hh

theorem activityMatrix_nonneg (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) :
    ∀ i j, 0 ≤ activityMatrix S q i j := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [activityMatrix] using add_nonneg (hS i i) (hq i)
  · simpa [activityMatrix, Matrix.diagonal_apply_ne _ hij] using hS i j

theorem activity_permanent_ge_product (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) :
    (∏ i, q i) ≤ Matrix.permanent (activityMatrix S q) := by
  rw [← Matrix.permanent_diagonal]
  apply permanent_mono _ _ (fun i j => by by_cases h : i = j <;> simp [h, hq])
  intro i j
  change Matrix.diagonal q i j ≤ S i j + Matrix.diagonal q i j
  exact le_add_of_nonneg_left (hS i j)

theorem activity_permanent_pos (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    0 < Matrix.permanent (activityMatrix S q) :=
  (Finset.prod_pos (fun i _ => hq i)).trans_le
    (activity_permanent_ge_product S q hS (fun i => (hq i).le))

theorem activity_permanent_le_product (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) :
    Matrix.permanent (activityMatrix S q) ≤ ∏ i, ((∑ j, S i j) + q i) := by
  have hh := permanent_le_product_row_sums _ (activityMatrix_nonneg S q hS hq)
  simpa [activityMatrix, Finset.sum_add_distrib, Matrix.diagonal_apply] using hh

theorem secondMoment_pos_off_centers (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    0 < (∫ x, ‖randomPolynomialValue w S a z x‖ ^ 2 ∂sampleMeasure L ι) := by
  rw [secondMoment_eq_permanent L w S hS]
  exact activity_permanent_pos _ _ hS (fun i => sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))))

theorem permanentPressure_bounds (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    (∑ i, Real.log (diagonalActivity a z i)) / (2 * Fintype.card ι) ≤ permanentPressure S a z ∧
      permanentPressure S a z ≤ (∑ i, Real.log ((∑ j, S i j) + diagonalActivity a z i)) /
        (2 * Fintype.card ι) := by
  have hq : ∀ i, 0 < diagonalActivity a z i := fun i =>
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))
  have hd : ∀ i, 0 < (∑ j, S i j) + diagonalActivity a z i := fun i =>
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun j _ => hS i j)) (hq i)
  have hl := Real.log_le_log (Finset.prod_pos (fun i _ => hq i))
    (activity_permanent_ge_product S _ hS (fun i => (hq i).le))
  have hu := Real.log_le_log (activity_permanent_pos S _ hS hq)
    (activity_permanent_le_product S _ hS (fun i => (hq i).le))
  rw [Real.log_prod (fun i _ => (hq i).ne')] at hl
  rw [Real.log_prod (fun i _ => (hd i).ne')] at hu
  exact ⟨div_le_div_of_nonneg_right hl (by positivity), div_le_div_of_nonneg_right hu (by positivity)⟩

end EllipticLaw.Section4
