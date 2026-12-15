module

public import EllipticLaw.Section5.LayerSubsetEnumeration
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Expanding a scalar-shifted product by subset cardinality -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {β R : Type*} [Fintype β] [DecidableEq β] [CommSemiring R]

theorem sum_finsets_by_card (f : Finset β → R) :
    (∑ J : Finset β, f J) = ∑ K : Fin (Fintype.card β + 1),
      ∑ J ∈ (Finset.univ : Finset β).powersetCard K.val, f J := by
  classical
  have hTerm (J : Finset β) : f J =
      ∑ K : Fin (Fintype.card β + 1), if J.card = K.val then f J else 0 := by
    let K₀ : Fin (Fintype.card β + 1) := ⟨J.card, Nat.lt_succ_of_le (Finset.card_le_univ J)⟩
    rw [Finset.sum_eq_single K₀]
    · exact (if_pos rfl).symm
    · intro K _ hK
      apply if_neg
      intro he
      exact hK (Fin.ext he.symm)
    · simp
  calc
    _ = ∑ J : Finset β, ∑ K : Fin (Fintype.card β + 1),
        if J.card = K.val then f J else 0 := Finset.sum_congr rfl (fun J _ => hTerm J)
    _ = ∑ K : Fin (Fintype.card β + 1), ∑ J : Finset β,
        if J.card = K.val then f J else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun K _ => sum_finsets_fixed_card K.val f)

theorem product_scalar_add_eq_elementary (a : β → R) (s : R) :
    (∏ j, (a j + s)) = ∑ K : Fin (Fintype.card β + 1),
      s ^ (Fintype.card β - K.val) * elementarySubsetSum a K.val := by
  classical
  rw [Fintype.prod_add]
  simp only [Finset.prod_const, Finset.card_compl]
  rw [sum_finsets_by_card]
  apply Finset.sum_congr rfl
  intro K _
  unfold elementarySubsetSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [(Finset.mem_powersetCard.mp hJ).2, mul_comm]

end EllipticLaw.Section5
