module

public import EllipticLaw.Section5.LayerBlockPermanent

/-! # Permanents of column-constant matrices and permuted column blocks -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ β R : Type*} [CommSemiring R]

theorem permanent_columnConstant [Fintype ι] [DecidableEq ι] (w : ι → R) :
    Matrix.permanent (fun _ j : ι => w j) =
      (Nat.factorial (Fintype.card ι) : R) * ∏ j, w j := by
  simp only [Matrix.permanent, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, nsmul_eq_mul]

theorem permanent_layerColumnMatrix [Fintype κ] [DecidableEq κ]
    [Fintype β] [DecidableEq β] (σ : Equiv.Perm κ) (w : κ → β → R) :
    Matrix.permanent (layerBlockMatrix σ (fun k _ j => w k j)) =
      (Nat.factorial (Fintype.card β) : R) ^ Fintype.card κ * ∏ k, ∏ j, w k j := by
  rw [permanent_layerBlockMatrix]
  simp only [permanent_columnConstant, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

end EllipticLaw.Section5
