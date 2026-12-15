module

public import EllipticLaw.Section5.TreeMessageBounds

/-! # Averaged perturbation estimates for rooted-tree message updates -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι]

def averageMessageDifference (f g : ι → ℂ) : ℝ :=
  (∑ i, ‖f i - g i‖) / Fintype.card ι

def averageProfileDifference (S T : Profile ι) : ℝ :=
  (∑ i, ∑ j, |S i j - T i j|) / Fintype.card ι

theorem averageMessageDifference_nonneg (f g : ι → ℂ) : 0 ≤ averageMessageDifference f g :=
  div_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _)) (Nat.cast_nonneg _)

theorem averageProfileDifference_nonneg (S T : Profile ι) : 0 ≤ averageProfileDifference S T :=
  div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))) (Nat.cast_nonneg _)

theorem treeWeightedMessage_difference_bound (S T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    {B : ℝ} (f f' : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ B) (i : ι) :
    ‖treeWeightedMessage S f i - treeWeightedMessage T f' i‖ ≤
      B * (∑ j, |S i j - T i j|) + ∑ j, T i j * ‖f j - f' j‖ := by
  have hId : treeWeightedMessage S f i - treeWeightedMessage T f' i =
      ∑ j, (((S i j - T i j : ℝ) : ℂ) * f j + (T i j : ℂ) * (f j - f' j)) := by
    rw [treeWeightedMessage, treeWeightedMessage, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hId]
  calc
    _ ≤ ∑ j, ‖((S i j - T i j : ℝ) : ℂ) * f j + (T i j : ℂ) * (f j - f' j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (|S i j - T i j| * B + T i j * ‖f j - f' j‖) := by
      apply Finset.sum_le_sum
      intro j _
      have hNorm := norm_add_le (((S i j - T i j : ℝ) : ℂ) * f j)
        ((T i j : ℂ) * (f j - f' j))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hT i j)] at hNorm
      exact hNorm.trans (add_le_add (mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)) (le_refl _))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring

theorem treeMessageStep_difference_bound (S T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    {M B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hRows : ∀ i, (∑ j, T i j) ≤ M)
    (f f' g g' : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ B) (hf' : ∀ i, ‖f' i‖ ≤ B)
    (hg : ∀ i, ‖g i‖ ≤ G) (i : ι) :
    ‖treeMessageStep S f g i - treeMessageStep T f' g' i‖ ≤
      B * G * (∑ j, |S i j - T i j|) + G * (∑ j, T i j * ‖f j - f' j‖) +
        M * B * ‖g i - g' i‖ := by
  have hId : treeMessageStep S f g i - treeMessageStep T f' g' i =
      (treeWeightedMessage S f i - treeWeightedMessage T f' i) * g i +
        treeWeightedMessage T f' i * (g i - g' i) := by unfold treeMessageStep; ring
  have hDiff := treeWeightedMessage_difference_bound S T hT f f' hf i
  have hWeighted := treeWeightedMessage_norm_bound T hT hB hRows f' hf' i
  have hDiff0 := (norm_nonneg _).trans hDiff
  rw [hId]
  calc
    _ ≤ ‖(treeWeightedMessage S f i - treeWeightedMessage T f' i) * g i‖ +
        ‖treeWeightedMessage T f' i * (g i - g' i)‖ := norm_add_le _ _
    _ ≤ (B * (∑ j, |S i j - T i j|) + ∑ j, T i j * ‖f j - f' j‖) * G +
        M * B * ‖g i - g' i‖ := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hDiff (hg i) (norm_nonneg _) hDiff0)
        (mul_le_mul_of_nonneg_right hWeighted (norm_nonneg _))
    _ = _ := by ring

theorem treeMessageStep_average_difference (S T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    {M B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hRows : ∀ i, (∑ j, T i j) ≤ M) (hCols : ∀ j, (∑ i, T i j) ≤ M)
    (f f' g g' : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ B) (hf' : ∀ i, ‖f' i‖ ≤ B)
    (hg : ∀ i, ‖g i‖ ≤ G) :
    averageMessageDifference (treeMessageStep S f g) (treeMessageStep T f' g') ≤
      B * G * averageProfileDifference S T + M * G * averageMessageDifference f f' +
        M * B * averageMessageDifference g g' := by
  have hCol : (∑ i, ∑ j, T i j * ‖f j - f' j‖) ≤ M * ∑ j, ‖f j - f' j‖ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    calc
      _ ≤ ∑ j, M * ‖f j - f' j‖ := Finset.sum_le_sum
        (fun j _ => mul_le_mul_of_nonneg_right (hCols j) (norm_nonneg _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hTotal : (∑ i, ‖treeMessageStep S f g i - treeMessageStep T f' g' i‖) ≤
      B * G * (∑ i, ∑ j, |S i j - T i j|) + M * G * (∑ i, ‖f i - f' i‖) +
        M * B * (∑ i, ‖g i - g' i‖) := by
    calc
      _ ≤ ∑ i, (B * G * (∑ j, |S i j - T i j|) + G * (∑ j, T i j * ‖f j - f' j‖) +
          M * B * ‖g i - g' i‖) := Finset.sum_le_sum
        (fun i _ => treeMessageStep_difference_bound S T hT hB hG hRows f f' g g' hf hf' hg i)
      _ = B * G * (∑ i, ∑ j, |S i j - T i j|) + G * (∑ i, ∑ j, T i j * ‖f j - f' j‖) +
          M * B * (∑ i, ‖g i - g' i‖) := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hCol hG]
  unfold averageMessageDifference averageProfileDifference
  exact (div_le_div_of_nonneg_right hTotal (Nat.cast_nonneg (Fintype.card ι))).trans_eq (by ring)

end EllipticLaw.Section5
