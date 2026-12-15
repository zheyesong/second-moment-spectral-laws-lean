module

public import EllipticLaw.Section5.TreeWeights

/-! # Bounded rooted-tree message updates -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι]

def treeWeightedMessage (S : Profile ι) (f : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, (S i j : ℂ) * f j

def treeMessageStep (S : Profile ι) (f g : ι → ℂ) (i : ι) : ℂ :=
  treeWeightedMessage S f i * g i

theorem treeWeightedMessage_norm_sum_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (f : ι → ℂ) (i : ι) :
    ‖treeWeightedMessage S f i‖ ≤ ∑ j, S i j * ‖f j‖ := by
  unfold treeWeightedMessage
  calc
    _ ≤ ∑ j, ‖(S i j : ℂ) * f j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS i _)]

theorem treeWeightedMessage_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M B : ℝ} (hB : 0 ≤ B) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ B) (i : ι) : ‖treeWeightedMessage S f i‖ ≤ M * B := by
  calc
    _ ≤ ∑ j, S i j * ‖f j‖ := treeWeightedMessage_norm_sum_bound S hS f i
    _ ≤ ∑ j, S i j * B := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf j) (hS i j))
    _ = (∑ j, S i j) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hRows i) hB

theorem treeMessageStep_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (f g : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ G) (i : ι) :
    ‖treeMessageStep S f g i‖ ≤ M * B * G := by
  rw [treeMessageStep, norm_mul]
  have hWeighted := treeWeightedMessage_norm_bound S hS hB hRows f hf i
  have hMB : 0 ≤ M * B := (norm_nonneg (treeWeightedMessage S f i)).trans hWeighted
  exact mul_le_mul hWeighted (hg i) (norm_nonneg _) hMB

end EllipticLaw.Section5
