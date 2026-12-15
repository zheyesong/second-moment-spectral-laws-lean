module

public import EllipticLaw.Section4.Rescaling

/-! # Permanent comparison under an increase of diagonal activities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem activity_permanent_mono (S T : Profile ι) (q q' : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hST : ∀ i j, S i j ≤ T i j) (hqq' : ∀ i, q i ≤ q' i) :
    Matrix.permanent (activityMatrix S q) ≤ Matrix.permanent (activityMatrix T q') := by
  apply permanent_mono _ _ (activityMatrix_nonneg S q hS hq)
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq] using
      add_le_add (hST i i) (hqq' i)
  · simpa only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero] using hST i j

theorem activityMatrix_ratio_upper (S : Profile ι) (q q' : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hqq' : ∀ i, q i ≤ q' i) (i j : ι) :
    activityMatrix S q' i j ≤ (q' i / q i) * activityMatrix S q i j := by
  have hr : 1 ≤ q' i / q i := (le_div_iff₀ (hq i)).mpr (by simpa using hqq' i)
  have hmul := mul_le_mul_of_nonneg_right hr (hS i j)
  by_cases hij : i = j
  · subst j
    simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq]
    have he : q' i / q i * q i = q' i := div_mul_cancel₀ _ (hq i).ne'
    nlinarith
  · simpa only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero, one_mul]
      using hmul

theorem activity_permanent_ratio_bounds (S : Profile ι) (q q' : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hqq' : ∀ i, q i ≤ q' i) :
    Matrix.permanent (activityMatrix S q) ≤ Matrix.permanent (activityMatrix S q') ∧
      Matrix.permanent (activityMatrix S q') ≤ (∏ i, q' i / q i) * Matrix.permanent (activityMatrix S q) := by
  refine ⟨activity_permanent_mono S S q q' hS (fun i => (hq i).le) (fun _ _ => le_rfl) hqq', ?_⟩
  have hh := permanent_mono (activityMatrix S q')
    (fun i j => (q' i / q i) * (1 : ℝ) * activityMatrix S q i j)
    (activityMatrix_nonneg S q' hS (fun i => (hq i).le.trans (hqq' i)))
    (fun i j => by simpa only [mul_one] using activityMatrix_ratio_upper S q q' hS hq hqq' i j)
  rw [permanent_row_column_scale] at hh
  simpa only [Finset.prod_const_one, mul_one] using hh

theorem log_activity_permanent_ratio_bounds (S : Profile ι) (q q' : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hqq' : ∀ i, q i ≤ q' i) :
    0 ≤ Real.log (Matrix.permanent (activityMatrix S q')) - Real.log (Matrix.permanent (activityMatrix S q)) ∧
      Real.log (Matrix.permanent (activityMatrix S q')) - Real.log (Matrix.permanent (activityMatrix S q)) ≤
        ∑ i, Real.log (q' i / q i) := by
  have hp := activity_permanent_pos S q hS hq
  have hp' := activity_permanent_pos S q' hS (fun i => (hq i).trans_le (hqq' i))
  have hr : ∀ i, 0 < q' i / q i := fun i => div_pos ((hq i).trans_le (hqq' i)) (hq i)
  have hh := activity_permanent_ratio_bounds S q q' hS hq hqq'
  have hl := Real.log_le_log hp hh.1
  have hu := Real.log_le_log hp' hh.2
  rw [Real.log_mul (Finset.prod_pos (fun i _ => hr i)).ne' hp.ne',
    Real.log_prod (fun i _ => (hr i).ne')] at hu
  constructor <;> linarith

theorem log_activity_permanent_raise_floor (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (t : ℝ) :
    0 ≤ Real.log (Matrix.permanent (activityMatrix S (fun i => max (q i) t))) -
      Real.log (Matrix.permanent (activityMatrix S q)) ∧
    Real.log (Matrix.permanent (activityMatrix S (fun i => max (q i) t))) -
      Real.log (Matrix.permanent (activityMatrix S q)) ≤
        ∑ i, Real.log (max (q i) t / q i) :=
  log_activity_permanent_ratio_bounds S q _ hS hq (fun i => le_max_left _ _)

end EllipticLaw.Section4
