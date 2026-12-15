module

public import EllipticLaw.Section5.AnnularGapDistribution
public import EllipticLaw.Section4.RowColumnNormalization
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The finite directed block-cycle construction of Theorem 5.3

All ordinary links have variance 1/m; the distinguished link has column
variances w_j/m. The construction and bounds are independent of its later
permanent asymptotics.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Nonempty β]

def cycleLinkWeight (c : κ) (w : β → ℝ) (k : κ) (j : β) : ℝ := if k = c then w j else 1

def weightedCycleProfile (σ : Equiv.Perm κ) (c : κ) (w : β → ℝ) : Profile (κ × β) :=
  fun i j => if j.1 = σ i.1 then cycleLinkWeight c w i.1 j.2 / Fintype.card β else 0

theorem cycleLinkWeight_bounds (c : κ) {w : β → ℝ}
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (k : κ) (j : β) :
    0 ≤ cycleLinkWeight c w k j ∧ cycleLinkWeight c w k j ≤ 1 := by
  unfold cycleLinkWeight
  split_ifs
  · exact hw j
  · exact ⟨zero_le_one, le_rfl⟩

theorem weightedCycleProfile_nonneg (σ : Equiv.Perm κ) (c : κ) {w : β → ℝ}
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (i j : κ × β) :
    0 ≤ weightedCycleProfile σ c w i j := by
  unfold weightedCycleProfile
  split_ifs
  · exact div_nonneg (cycleLinkWeight_bounds c hw _ _).1 (Nat.cast_nonneg _)
  · exact le_rfl

theorem weightedCycleProfile_entry_cap (σ : Equiv.Perm κ) (c : κ) {w : β → ℝ}
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (i j : κ × β) :
    weightedCycleProfile σ c w i j ≤ 1 / Fintype.card β := by
  unfold weightedCycleProfile
  split_ifs
  · exact div_le_div_of_nonneg_right (cycleLinkWeight_bounds c hw _ _).2 (Nat.cast_nonneg _)
  · positivity

theorem weightedCycleProfile_row_sum (σ : Equiv.Perm κ) (c : κ) (w : β → ℝ) (i : κ × β) :
    (∑ j, weightedCycleProfile σ c w i j) = (∑ j : β, cycleLinkWeight c w i.1 j) / Fintype.card β := by
  simp only [weightedCycleProfile, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_div]

theorem weightedCycleProfile_column_sum (σ : Equiv.Perm κ) (c : κ) (w : β → ℝ) (j : κ × β) :
    (∑ i, weightedCycleProfile σ c w i j) = cycleLinkWeight c w (σ.symm j.1) j.2 := by
  simp only [weightedCycleProfile, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← σ.symm.sum_comp (fun k => (Fintype.card β : ℝ) *
    (if j.1 = σ k then cycleLinkWeight c w k j.2 / Fintype.card β else 0))]
  simp only [Equiv.apply_symm_apply, mul_ite, mul_zero,
    mul_div_cancel_left₀ _ (show (Fintype.card β : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero),
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

theorem weightedCycleProfile_variance_bounds (σ : Equiv.Perm κ) (c : κ) {w : β → ℝ}
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    (∀ i, (∑ j, weightedCycleProfile σ c w i j) ≤ 1) ∧
      (∀ j, (∑ i, weightedCycleProfile σ c w i j) ≤ 1) := by
  constructor
  · intro i
    rw [weightedCycleProfile_row_sum]
    apply (div_le_one (by positivity : (0 : ℝ) < Fintype.card β)).mpr
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => (cycleLinkWeight_bounds c hw i.1 j).2)
  · intro j
    rw [weightedCycleProfile_column_sum]
    exact (cycleLinkWeight_bounds c hw _ _).2

def diskAnnulusCycleWeights (α b : ℝ) (L : ℕ) (p : β → ℝ) (j : β) : ℝ :=
  if p j ≤ b then α ^ L else 1

theorem diskAnnulusCycleWeights_bounds {α b : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (L : ℕ) (p : β → ℝ) (j : β) :
    0 ≤ diskAnnulusCycleWeights α b L p j ∧ diskAnnulusCycleWeights α b L p j ≤ 1 := by
  unfold diskAnnulusCycleWeights
  split_ifs
  · exact ⟨pow_nonneg hα _, pow_le_one₀ hα hα1⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem diskAnnulusCycleWeights_eq_quantile {α b : ℝ} (L : ℕ) (p : β → ℝ)
    (hp : ∀ j, p j ≠ 0) (j : β) :
    diskAnnulusCycleWeights α b L p j = (annularGapQuantile α b (p j) / p j) ^ L := by
  unfold diskAnnulusCycleWeights annularGapQuantile
  split_ifs <;> simp only [mul_div_cancel_right₀ _ (hp j), div_self (hp j), one_pow]

end EllipticLaw.Section5
