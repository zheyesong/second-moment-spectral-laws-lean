module

public import EllipticLaw.Section5.TreeMessagePerturbation

/-! # Recursive marked rooted-plane-tree messages

An attachment joins the branch root to the trunk root by a new edge.
The trunk root remains the root of the result.
The finite graph and Wick-word identifications are separate from these bounds.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

inductive MarkedPlaneTree where
  | vertex : ℕ → ℕ → MarkedPlaneTree
  | attach : MarkedPlaneTree → MarkedPlaneTree → MarkedPlaneTree

def markedPlaneMessage {ι : Type*} [Fintype ι] (t : MarkedPlaneTree)
    (S : Profile ι) (a : ι → ℂ) : ι → ℂ :=
  match t with
  | .vertex k ℓ => fun i => a i ^ k * star (a i) ^ ℓ
  | .attach branch trunk => treeMessageStep S (markedPlaneMessage branch S a) (markedPlaneMessage trunk S a)

def markedPlaneBound (M A : ℝ) : MarkedPlaneTree → ℝ
  | .vertex k ℓ => A ^ (k + ℓ)
  | .attach branch trunk => M * markedPlaneBound M A branch * markedPlaneBound M A trunk

def markedPlaneStabilityConstant (M A : ℝ) : MarkedPlaneTree → ℝ
  | .vertex _ _ => 0
  | .attach branch trunk =>
      markedPlaneBound M A branch * markedPlaneBound M A trunk +
      M * markedPlaneBound M A trunk * markedPlaneStabilityConstant M A branch +
      M * markedPlaneBound M A branch * markedPlaneStabilityConstant M A trunk

theorem markedPlaneBound_nonneg {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (t : MarkedPlaneTree) :
    0 ≤ markedPlaneBound M A t := by
  induction t with
  | vertex k ℓ => exact pow_nonneg hA _
  | attach branch trunk hb ht => exact mul_nonneg (mul_nonneg hM hb) ht

theorem markedPlaneStabilityConstant_nonneg {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (t : MarkedPlaneTree) : 0 ≤ markedPlaneStabilityConstant M A t := by
  induction t with
  | vertex k ℓ => exact le_rfl
  | attach branch trunk hb ht =>
    exact add_nonneg (add_nonneg
      (mul_nonneg (markedPlaneBound_nonneg hM hA branch) (markedPlaneBound_nonneg hM hA trunk))
      (mul_nonneg (mul_nonneg hM (markedPlaneBound_nonneg hM hA trunk)) hb))
      (mul_nonneg (mul_nonneg hM (markedPlaneBound_nonneg hM hA branch)) ht)

theorem markedPlaneMessage_norm_bound {ι : Type*} [Fintype ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ i, (∑ j, S i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    (t : MarkedPlaneTree) : ∀ i, ‖markedPlaneMessage t S a i‖ ≤ markedPlaneBound M A t := by
  induction t with
  | vertex k ℓ =>
    intro i
    calc
      _ = ‖a i‖ ^ (k + ℓ) := by simp only [markedPlaneMessage, norm_mul, norm_pow, norm_star, pow_add]
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (ha i) _
  | attach branch trunk hb ht =>
    exact treeMessageStep_norm_bound S hS (markedPlaneBound_nonneg hM hA branch)
      (markedPlaneBound_nonneg hM hA trunk) hRows _ _ hb ht

theorem markedPlaneMessage_average_stability {ι : Type*} [Fintype ι] (S T : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hT : ∀ i j, 0 ≤ T i j) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ i, (∑ j, S i j) ≤ M) (hRowsT : ∀ i, (∑ j, T i j) ≤ M)
    (hColsT : ∀ j, (∑ i, T i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    (t : MarkedPlaneTree) :
    averageMessageDifference (markedPlaneMessage t S a) (markedPlaneMessage t T a) ≤
      markedPlaneStabilityConstant M A t * averageProfileDifference S T := by
  induction t with
  | vertex k ℓ => simp only [markedPlaneMessage, averageMessageDifference, sub_self,
      norm_zero, Finset.sum_const_zero, zero_div, markedPlaneStabilityConstant, zero_mul, le_refl]
  | attach branch trunk hb ht =>
    have hStep := treeMessageStep_average_difference S T hT
      (markedPlaneBound_nonneg hM hA branch) (markedPlaneBound_nonneg hM hA trunk) hRowsT hColsT
      (markedPlaneMessage branch S a) (markedPlaneMessage branch T a)
      (markedPlaneMessage trunk S a) (markedPlaneMessage trunk T a)
      (markedPlaneMessage_norm_bound S hS hM hA hRowsS a ha branch)
      (markedPlaneMessage_norm_bound T hT hM hA hRowsT a ha branch)
      (markedPlaneMessage_norm_bound S hS hM hA hRowsS a ha trunk)
    have hBranch := mul_le_mul_of_nonneg_left hb
      (mul_nonneg hM (markedPlaneBound_nonneg hM hA trunk))
    have hTrunk := mul_le_mul_of_nonneg_left ht
      (mul_nonneg hM (markedPlaneBound_nonneg hM hA branch))
    change averageMessageDifference
      (treeMessageStep S (markedPlaneMessage branch S a) (markedPlaneMessage trunk S a))
      (treeMessageStep T (markedPlaneMessage branch T a) (markedPlaneMessage trunk T a)) ≤
      (markedPlaneBound M A branch * markedPlaneBound M A trunk +
      M * markedPlaneBound M A trunk * markedPlaneStabilityConstant M A branch +
      M * markedPlaneBound M A branch * markedPlaneStabilityConstant M A trunk) * _
    nlinarith [hStep, hBranch, hTrunk]

def markedPlaneWeight {ι : Type*} [Fintype ι] (t : MarkedPlaneTree) (S : Profile ι) (a : ι → ℂ) : ℂ :=
  (∑ i, markedPlaneMessage t S a i) / Fintype.card ι

theorem norm_markedPlaneWeight_difference {ι : Type*} [Fintype ι]
    (t : MarkedPlaneTree) (S T : Profile ι) (a : ι → ℂ) :
    ‖markedPlaneWeight t S a - markedPlaneWeight t T a‖ ≤
      averageMessageDifference (markedPlaneMessage t S a) (markedPlaneMessage t T a) := by
  rw [markedPlaneWeight, markedPlaneWeight, ← sub_div, ← Finset.sum_sub_distrib, norm_div]
  rw [show ‖(Fintype.card ι : ℂ)‖ = (Fintype.card ι : ℝ) by simp]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem markedPlaneWeight_stability {ι : Type*} [Fintype ι] (S T : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hT : ∀ i j, 0 ≤ T i j) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ i, (∑ j, S i j) ≤ M) (hRowsT : ∀ i, (∑ j, T i j) ≤ M)
    (hColsT : ∀ j, (∑ i, T i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    (t : MarkedPlaneTree) :
    ‖markedPlaneWeight t S a - markedPlaneWeight t T a‖ ≤
      markedPlaneStabilityConstant M A t * averageProfileDifference S T :=
  (norm_markedPlaneWeight_difference t S T a).trans
    (markedPlaneMessage_average_stability S T hS hT hM hA hRowsS hRowsT hColsT a ha t)

end EllipticLaw.Section5
