module

public import EllipticLaw.Section5.CyclePrincipalPermanent
public import EllipticLaw.Section5.LayerSubsetEnumeration

/-! # Grouping cycle principal contributions by their common active-layer size -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]

def cyclePrincipalCoefficient (L K : ℕ) : ℝ :=
  (Nat.factorial K : ℝ) ^ (L + 1) / (Fintype.card β : ℝ) ^ ((L + 1) * K)

theorem cycle_principal_contribution_decomposition {L : ℕ} (c : Fin (L + 1))
    (w : β → ℝ) (q : ℝ) (I : Finset (Fin (L + 1) × β)) :
    Matrix.permanent (fun i j : ↥I =>
      weightedCycleProfile (finRotate (L + 1)) c w i.val j.val) *
        q ^ ((L + 1) * Fintype.card β - I.card) =
    ∑ K : Fin (Fintype.card β + 1),
      if ∀ k, (activeLayer I k).card = K.val then
        cyclePrincipalCoefficient (β := β) L K.val *
          (∏ b ∈ activeLayer I (finRotate (L + 1) c), w b) *
            q ^ ((L + 1) * (Fintype.card β - K.val)) else 0 := by
  classical
  let K₀ : Fin (Fintype.card β + 1) :=
    ⟨(activeLayer I 0).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  by_cases h : ∀ k, (activeLayer I k).card = K₀.val
  · rw [Finset.sum_eq_single K₀]
    · rw [if_pos h, weightedCycleProfile_principal_permanent _ _ _ _ K₀.val h,
        uniform_active_card I K₀.val h]
      simp only [Fintype.card_fin, cyclePrincipalCoefficient, Nat.mul_sub_left_distrib]
    · intro K _ hK
      apply if_neg
      intro hAll
      apply hK
      apply Fin.ext
      exact (hAll 0).symm
    · simp
  · obtain ⟨k, hk⟩ := not_forall.mp h
    have hUnequal : (activeLayer I k).card ≠ (activeLayer I 0).card := hk
    rw [weightedCycleProfile_principal_permanent_zero c w I k hUnequal, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro K _
    apply if_neg
    intro hAll
    exact hUnequal ((hAll k).trans (hAll 0).symm)

end EllipticLaw.Section5
