module

public import EllipticLaw.Section4.Rescaling
public import EllipticLaw.Section4.LogarithmicRowTails

/-! # Removing diagonal variances in the permanent pressure

This is the finite permanent estimate in the first reduction of Proposition 4.6.
It does not assert a comparison with a Brown measure.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def removeDiagonal (S : Profile ι) : Profile ι := fun i j => if i = j then 0 else S i j

theorem removeDiagonal_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ removeDiagonal S i j := by
  intro i j
  by_cases h : i = j <;> simp [removeDiagonal, h, hS]

theorem removeDiagonal_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, removeDiagonal S i j ≤ S i j := by
  intro i j
  by_cases h : i = j <;> simp [removeDiagonal, h, hS]

theorem activity_removeDiagonal_sandwich (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (i j : ι) :
    activityMatrix (removeDiagonal S) q i j ≤ activityMatrix S q i j ∧
      activityMatrix S q i j ≤ (1 + S i i / q i) * activityMatrix (removeDiagonal S) q i j := by
  constructor
  · change removeDiagonal S i j + Matrix.diagonal q i j ≤ S i j + Matrix.diagonal q i j
    linarith [removeDiagonal_le S hS i j]
  · by_cases h : i = j
    · subst j
      simp only [activityMatrix, Matrix.add_apply, removeDiagonal, if_pos rfl,
        Matrix.diagonal_apply_eq, if_true, zero_add]
      have hh : (1 + S i i / q i) * q i = S i i + q i := by
        field_simp [(hq i).ne']
        <;> ring
      exact hh.ge
    · simp only [activityMatrix, Matrix.add_apply, removeDiagonal, if_neg h,
        Matrix.diagonal_apply_ne _ h, add_zero]
      have hratio : 0 ≤ S i i / q i := div_nonneg (hS i i) (hq i).le
      nlinarith [mul_nonneg hratio (hS i j)]

theorem activity_permanent_removeDiagonal_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    Matrix.permanent (activityMatrix (removeDiagonal S) q) ≤ Matrix.permanent (activityMatrix S q) ∧
      Matrix.permanent (activityMatrix S q) ≤
        (∏ i, (1 + S i i / q i)) * Matrix.permanent (activityMatrix (removeDiagonal S) q) := by
  constructor
  · exact permanent_mono _ _
      (activityMatrix_nonneg _ q (removeDiagonal_nonneg S hS) (fun i => (hq i).le))
      (fun i j => (activity_removeDiagonal_sandwich S q hS hq i j).1)
  · have hh := permanent_mono (activityMatrix S q)
      (fun i j => (1 + S i i / q i) * (1 : ℝ) * activityMatrix (removeDiagonal S) q i j)
      (activityMatrix_nonneg S q hS (fun i => (hq i).le))
      (fun i j => by simpa only [mul_one] using (activity_removeDiagonal_sandwich S q hS hq i j).2)
    rw [permanent_row_column_scale] at hh
    simpa only [Finset.prod_const_one, mul_one] using hh

theorem log_activity_permanent_removeDiagonal_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    0 ≤ Real.log (Matrix.permanent (activityMatrix S q)) -
      Real.log (Matrix.permanent (activityMatrix (removeDiagonal S) q)) ∧
    Real.log (Matrix.permanent (activityMatrix S q)) -
      Real.log (Matrix.permanent (activityMatrix (removeDiagonal S) q)) ≤
        ∑ i, Real.log (1 + S i i / q i) := by
  have hp := activity_permanent_pos S q hS hq
  have hp' := activity_permanent_pos _ q (removeDiagonal_nonneg S hS) hq
  have hf : ∀ i, 0 < 1 + S i i / q i := fun i =>
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hS i i) (hq i).le)
  have hh := activity_permanent_removeDiagonal_bounds S q hS hq
  have hl := Real.log_le_log hp' hh.1
  have hu := Real.log_le_log hp hh.2
  rw [Real.log_mul (Finset.prod_pos (fun i _ => hf i)).ne' hp'.ne',
    Real.log_prod (fun i _ => (hf i).ne')] at hu
  constructor <;> linarith

theorem log_activity_permanent_removeDiagonal_le (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    Real.log (Matrix.permanent (activityMatrix S q)) -
      Real.log (Matrix.permanent (activityMatrix (removeDiagonal S) q)) ≤ ∑ i, S i i / q i := by
  apply (log_activity_permanent_removeDiagonal_bounds S q hS hq).2.trans
  apply Finset.sum_le_sum
  intro i _
  have hh := Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hS i i) (hq i).le))
  linarith

theorem log_activity_permanent_removeDiagonal_uniform_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) {q₀ ε : ℝ} (hq₀ : 0 < q₀)
    (hq : ∀ i, q₀ ≤ q i) (hε : ∀ i, S i i ≤ ε) :
    Real.log (Matrix.permanent (activityMatrix S q)) -
      Real.log (Matrix.permanent (activityMatrix (removeDiagonal S) q)) ≤ Fintype.card ι * (ε / q₀) := by
  apply (log_activity_permanent_removeDiagonal_le S q hS (fun i => hq₀.trans_le (hq i))).trans
  calc
    (∑ i, S i i / q i) ≤ ∑ _i : ι, ε / q₀ := by
      apply Finset.sum_le_sum
      intro i _
      exact (div_le_div_of_nonneg_left (hS i i) hq₀ (hq i)).trans
        (div_le_div_of_nonneg_right (hε i) hq₀.le)
    _ = _ := by simp

theorem normalized_log_permanent_diagonal_reduction_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (q : (n : ℕ) → Fin (n + 1) → ℝ)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq : ∀ n i, q₀ ≤ q n i) :
    Tendsto (fun n =>
      (Real.log (Matrix.permanent (activityMatrix (S.S n) (q n))) -
        Real.log (Matrix.permanent (activityMatrix (removeDiagonal (S.S n)) (q n)))) / (n + 1 : ℝ))
      atTop (nhds 0) := by
  obtain ⟨ε, hε, hlim⟩ := hS
  apply squeeze_zero (fun n => ?_) (fun n => ?_)
    (by simpa using hlim.div_const q₀)
  · exact div_nonneg (log_activity_permanent_removeDiagonal_bounds _ _ (S.nonneg n)
      (fun i => hq₀.trans_le (hq n i))).1 (by positivity)
  · have hh := log_activity_permanent_removeDiagonal_uniform_bound _ _ (S.nonneg n) hq₀
      (hq n) (fun i => hε n i i)
    have hn : (0 : ℝ) < n + 1 := by positivity
    apply (div_le_iff₀ hn).mpr
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_comm] using hh

end EllipticLaw.Section4
