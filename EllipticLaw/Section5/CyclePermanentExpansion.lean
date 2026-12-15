module

public import EllipticLaw.Section5.CyclePrincipalCoefficients
public import EllipticLaw.Section5.ScalarPrincipalExpansion

/-! # Exact weighted block-cycle permanent expansion, equation (5.6) -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]

theorem weighted_cycle_permanent_expansion_binomial {L : ℕ} (c : Fin (L + 1))
    (w : β → ℝ) (q : ℝ) :
    Matrix.permanent (weightedCycleProfile (finRotate (L + 1)) c w +
      Matrix.diagonal (fun _ => q)) =
    ∑ K : Fin (Fintype.card β + 1),
      q ^ ((L + 1) * (Fintype.card β - K.val)) *
        (Nat.choose (Fintype.card β) K.val : ℝ) ^ L *
          cyclePrincipalCoefficient (β := β) L K.val * elementarySubsetSum w K.val := by
  classical
  rw [permanent_scalar_principal_expansion]
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp_rw [cycle_principal_contribution_decomposition]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  have hReindex :
      (∑ I : Finset (Fin (L + 1) × β),
        if ∀ k, (activeLayer I k).card = K.val then
          cyclePrincipalCoefficient (β := β) L K.val *
            (∏ b ∈ activeLayer I (finRotate (L + 1) c), w b) *
              q ^ ((L + 1) * (Fintype.card β - K.val)) else 0) =
      ∑ A : Fin (L + 1) → Finset β,
        if ∀ k, (A k).card = K.val then
          cyclePrincipalCoefficient (β := β) L K.val *
            (∏ b ∈ A (finRotate (L + 1) c), w b) *
              q ^ ((L + 1) * (Fintype.card β - K.val)) else 0 :=
    Fintype.sum_equiv layerFinsetEquiv _ _ (fun _ => rfl)
  rw [hReindex]
  have hTerm (A : Fin (L + 1) → Finset β) :
      (if ∀ k, (A k).card = K.val then
          cyclePrincipalCoefficient (β := β) L K.val *
            (∏ b ∈ A (finRotate (L + 1) c), w b) *
              q ^ ((L + 1) * (Fintype.card β - K.val)) else 0) =
      cyclePrincipalCoefficient (β := β) L K.val *
        q ^ ((L + 1) * (Fintype.card β - K.val)) *
          (if ∀ k, (A k).card = K.val then
            ∏ b ∈ A (finRotate (L + 1) c), w b else 0) := by
    split_ifs <;> ring
  simp_rw [hTerm, ← Finset.mul_sum]
  have hEnum : (∑ A : Fin (L + 1) → Finset β,
      if ∀ k, (A k).card = K.val then ∏ b ∈ A (finRotate (L + 1) c), w b else 0) =
      (Nat.choose (Fintype.card β) K.val : ℝ) ^ L * elementarySubsetSum w K.val := by
    have hh := weighted_layer_subset_enumeration (finRotate (L + 1) c) w K.val
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at hh
    calc
      _ = _ := Finset.sum_congr rfl (fun A _ => by
        by_cases hA : ∀ k, (A k).card = K.val
        · simp only [if_pos hA]
        · simp only [if_neg hA])
      _ = _ := hh
  rw [hEnum]
  ring

end EllipticLaw.Section5
