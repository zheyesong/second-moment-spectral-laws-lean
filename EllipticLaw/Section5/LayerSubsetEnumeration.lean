module

public import EllipticLaw.Section5.UniformActiveLayers
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Enumerating active subsets independently on the layers -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ β R : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

def layerFinsetEquiv : Finset (κ × β) ≃ (κ → Finset β) where
  toFun I := activeLayer I
  invFun A := Finset.univ.filter (fun p => p.2 ∈ A p.1)
  left_inv I := by ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_activeLayer, Prod.mk.eta]
  right_inv A := by funext k; ext b; simp only [mem_activeLayer,
    Finset.mem_filter, Finset.mem_univ, true_and]

variable [CommSemiring R]

def elementarySubsetSum (w : β → R) (K : ℕ) : R :=
  ∑ J ∈ (Finset.univ : Finset β).powersetCard K, ∏ b ∈ J, w b

theorem sum_finsets_fixed_card (K : ℕ) (f : Finset β → R) :
    (∑ J : Finset β, if J.card = K then f J else 0) =
      ∑ J ∈ (Finset.univ : Finset β).powersetCard K, f J := by
  classical
  have he : (Finset.univ : Finset (Finset β)).filter (fun J => J.card = K) =
      (Finset.univ : Finset β).powersetCard K := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
  rw [← Finset.sum_filter, he]

theorem sum_layer_card_constraints (K : ℕ) (f : κ → Finset β → R) :
    (∑ A : κ → Finset β, if ∀ k, (A k).card = K then ∏ k, f k (A k) else 0) =
      ∏ k, ∑ J ∈ (Finset.univ : Finset β).powersetCard K, f k J := by
  classical
  have hTerm (A : κ → Finset β) :
      (if ∀ k, (A k).card = K then ∏ k, f k (A k) else 0) =
        ∏ k, if (A k).card = K then f k (A k) else 0 := by
    by_cases hA : ∀ k, (A k).card = K
    · simp [hA]
    · rw [if_neg hA]
      obtain ⟨k, hk⟩ := not_forall.mp hA
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)).symm
  simp_rw [hTerm]
  rw [← Fintype.prod_sum (fun k (J : Finset β) => if J.card = K then f k J else 0)]
  exact Finset.prod_congr rfl (fun k _ => sum_finsets_fixed_card K (f k))

theorem weighted_layer_subset_enumeration (d : κ) (w : β → R) (K : ℕ) :
    (∑ A : κ → Finset β, if ∀ k, (A k).card = K then ∏ b ∈ A d, w b else 0) =
      (Nat.choose (Fintype.card β) K : R) ^ (Fintype.card κ - 1) *
        elementarySubsetSum w K := by
  classical
  have hProd (A : κ → Finset β) :
      (∏ k, if k = d then ∏ b ∈ A k, w b else 1) = ∏ b ∈ A d, w b :=
    Fintype.prod_ite_eq' d _
  simp_rw [← hProd]
  rw [sum_layer_card_constraints K (fun k J => if k = d then ∏ b ∈ J, w b else 1)]
  have hSum (k : κ) :
      (∑ J ∈ (Finset.univ : Finset β).powersetCard K,
        if k = d then ∏ b ∈ J, w b else 1) =
      if k = d then elementarySubsetSum w K else (Nat.choose (Fintype.card β) K : R) := by
    by_cases hk : k = d
    · simp only [hk, ite_true, elementarySubsetSum]
    · simp only [hk, ite_false, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, nsmul_eq_mul, mul_one]
  simp_rw [hSum]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ d)]
  have hErase : (∏ k ∈ Finset.univ.erase d,
      if k = d then elementarySubsetSum w K else (Nat.choose (Fintype.card β) K : R)) =
      (Nat.choose (Fintype.card β) K : R) ^ (Fintype.card κ - 1) := by
    rw [Finset.prod_congr rfl (fun k hk => if_neg (Finset.ne_of_mem_erase hk))]
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ d),
      Finset.card_univ]
  rw [hErase, if_pos rfl]

end EllipticLaw.Section5
