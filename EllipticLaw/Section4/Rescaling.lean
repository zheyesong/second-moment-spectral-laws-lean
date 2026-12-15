module

public import EllipticLaw.Section4.PermanentBounds

/-! # Section 4 variance rescaling and its exact permanent cost -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rescalingTotal (r c : ι → ℝ) : ℝ := ∑ i, r i + ∑ i, c i

def rescalingCost (r c : ι → ℝ) : ℝ := rescalingTotal r c / Fintype.card ι

def rescaleProfile (S : Profile ι) (r c : ι → ℝ) : Profile ι :=
  fun i j => Real.exp (-(r i + c j)) * S i j

theorem rescalingTotal_nonneg (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ rescalingTotal r c :=
  add_nonneg (Finset.sum_nonneg (fun i _ => hr i)) (Finset.sum_nonneg (fun i _ => hc i))

theorem rescalingCost_nonneg (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ rescalingCost r c := div_nonneg (rescalingTotal_nonneg r c hr hc) (Nat.cast_nonneg _)

theorem rescalingTotal_add (r c r' c' : ι → ℝ) :
    rescalingTotal (r + r') (c + c') = rescalingTotal r c + rescalingTotal r' c' := by
  simp only [rescalingTotal, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem rescalingCost_add (r c r' c' : ι → ℝ) :
    rescalingCost (r + r') (c + c') = rescalingCost r c + rescalingCost r' c' := by
  rw [rescalingCost, rescalingTotal_add, add_div]
  rfl

theorem rescaleProfile_comp (S : Profile ι) (r c r' c' : ι → ℝ) :
    rescaleProfile (rescaleProfile S r c) r' c' = rescaleProfile S (r + r') (c + c') := by
  ext i j
  dsimp [rescaleProfile]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem rescaleProfile_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (r c : ι → ℝ) :
    ∀ i j, 0 ≤ rescaleProfile S r c i j :=
  fun i j => mul_nonneg (Real.exp_pos _).le (hS i j)

theorem rescaleProfile_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) : ∀ i j, rescaleProfile S r c i j ≤ S i j := by
  intro i j
  have he : Real.exp (-(r i + c j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr i, hc j])
  exact (mul_le_mul_of_nonneg_right he (hS i j)).trans_eq (one_mul _)

theorem permanent_row_column_scale (A : Profile ι) (r c : ι → ℝ) :
    Matrix.permanent (fun i j => r i * c j * A i j) =
      (∏ i, r i) * (∏ j, c j) * Matrix.permanent A := by
  have hp (σ : Equiv.Perm ι) : (∏ i, r (σ i) * c i * A (σ i) i) =
      (∏ i, r i) * (∏ j, c j) * ∏ i, A (σ i) i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ]
  simp only [Matrix.permanent, hp, Finset.mul_sum]

theorem permanent_exp_rescaling (A : Profile ι) (r c : ι → ℝ) :
    Matrix.permanent (rescaleProfile A r c) =
      Real.exp (-rescalingTotal r c) * Matrix.permanent A := by
  have he : rescaleProfile A r c = (fun i j => Real.exp (-r i) * Real.exp (-c j) * A i j) := by
    ext i j
    dsimp [rescaleProfile]
    rw [← Real.exp_add]
    congr 2
    ring
  have hr : (∏ i, Real.exp (-r i)) = Real.exp (-(∑ i, r i)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hc : (∏ j, Real.exp (-c j)) = Real.exp (-(∑ j, c j)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  rw [he, permanent_row_column_scale, hr, hc, ← Real.exp_add]
  congr 2
  simp only [rescalingTotal]
  ring

theorem activity_rescaling_sandwich (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (i j : ι) :
    rescaleProfile (activityMatrix S q) r c i j ≤ activityMatrix (rescaleProfile S r c) q i j ∧
      activityMatrix (rescaleProfile S r c) q i j ≤ activityMatrix S q i j := by
  have hs := rescaleProfile_le S hS r c hr hc i j
  have he : Real.exp (-(r i + c j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr i, hc j])
  by_cases hij : i = j
  · subst j
    simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq, rescaleProfile] at *
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right he (hq i)]
    · linarith
  · simp only [activityMatrix, Matrix.add_apply, rescaleProfile, Matrix.diagonal_apply_ne _ hij, add_zero]
    exact ⟨le_rfl, hs⟩

theorem activity_permanent_rescaling_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    Real.exp (-rescalingTotal r c) * Matrix.permanent (activityMatrix S q) ≤
      Matrix.permanent (activityMatrix (rescaleProfile S r c) q) ∧
      Matrix.permanent (activityMatrix (rescaleProfile S r c) q) ≤ Matrix.permanent (activityMatrix S q) := by
  constructor
  · rw [← permanent_exp_rescaling]
    exact permanent_mono _ _ (rescaleProfile_nonneg _ (activityMatrix_nonneg S q hS hq) r c)
      (fun i j => (activity_rescaling_sandwich S q hS hq r c hr hc i j).1)
  · exact permanent_mono _ _ (activityMatrix_nonneg _ q (rescaleProfile_nonneg S hS r c) hq)
      (fun i j => (activity_rescaling_sandwich S q hS hq r c hr hc i j).2)

theorem log_activity_permanent_rescaling_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ Real.log (Matrix.permanent (activityMatrix S q)) -
      Real.log (Matrix.permanent (activityMatrix (rescaleProfile S r c) q)) ∧
    Real.log (Matrix.permanent (activityMatrix S q)) -
      Real.log (Matrix.permanent (activityMatrix (rescaleProfile S r c) q)) ≤ rescalingTotal r c := by
  have hp := activity_permanent_pos S q hS hq
  have hp' := activity_permanent_pos _ q (rescaleProfile_nonneg S hS r c) hq
  have hh := activity_permanent_rescaling_bounds S q hS (fun i => (hq i).le) r c hr hc
  have hu := Real.log_le_log hp' hh.2
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hp) hh.1
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp] at hl
  constructor <;> linarith

theorem permanentPressure_rescaling_bounds [Nonempty ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i)
    (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ permanentPressure S a z - permanentPressure (rescaleProfile S r c) a z ∧
      permanentPressure S a z - permanentPressure (rescaleProfile S r c) a z ≤ rescalingCost r c / 2 := by
  have hq : ∀ i, 0 < diagonalActivity a z i := fun i =>
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))
  have hh := log_activity_permanent_rescaling_bounds S _ hS hq r c hr hc
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [permanentPressure, ← sub_div]
  refine ⟨div_nonneg hh.1 (by positivity), ?_⟩
  calc
    _ ≤ rescalingTotal r c / (2 * Fintype.card ι) := div_le_div_of_nonneg_right hh.2 (by positivity)
    _ = _ := by unfold rescalingCost; ring

end EllipticLaw.Section4
