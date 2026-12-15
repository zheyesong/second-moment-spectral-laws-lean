module

public import EllipticLaw.Section5.LayerSubsetEnumeration
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Uniform elementary-symmetric bounds for decreasing nonnegative weights -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem strictMono_fin_value_lower {K m : ℕ} (f : Fin K → Fin m) (hf : StrictMono f)
    (i : Fin K) : i.val ≤ (f i).val := by
  cases K with
  | zero => exact Fin.elim0 i
  | succ K =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i hi =>
      have hh := hf (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      change (f i.castSucc).val < (f i.succ).val at hh
      change i.val ≤ (f i.castSucc).val at hi
      change i.val + 1 ≤ (f i.succ).val
      omega

def prefixWeightProduct {m : ℕ} (w : Fin m → ℝ) (K : ℕ) (hK : K ≤ m) : ℝ :=
  ∏ i : Fin K, w (Fin.castLE hK i)

theorem prefixWeightProduct_nonneg {m K : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hK : K ≤ m) : 0 ≤ prefixWeightProduct w K hK :=
  Finset.prod_nonneg (fun i _ => hw _)

theorem subset_product_le_prefix {m K : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hMono : Antitone w) (hK : K ≤ m)
    (J : Finset (Fin m)) (hJ : J.card = K) :
    (∏ b ∈ J, w b) ≤ prefixWeightProduct w K hK := by
  classical
  calc
    _ = ∏ i : Fin K, w (J.orderEmbOfFin hJ i) := by
      change (∏ b ∈ J, w b) = ∏ i : Fin K, w ((J.orderIsoOfFin hJ).toEquiv i).val
      simpa only [Finset.prod_coe_sort] using
        ((J.orderIsoOfFin hJ).toEquiv.prod_comp (fun b : ↥J => w b.val)).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ => hw _)
      intro i _
      apply hMono
      exact strictMono_fin_value_lower _ (J.orderEmbOfFin hJ).strictMono i

theorem elementarySubsetSum_bounds {m K : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hMono : Antitone w) (hK : K ≤ m) :
    prefixWeightProduct w K hK ≤ elementarySubsetSum w K ∧
      elementarySubsetSum w K ≤ (Nat.choose m K : ℝ) * prefixWeightProduct w K hK := by
  classical
  let J := (Finset.univ : Finset (Fin K)).map (Fin.castLEEmb hK)
  have hJ : J.card = K := by simp only [J, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hp : (∏ b ∈ J, w b) = prefixWeightProduct w K hK := by
    simp only [J, Finset.prod_map, Fin.coe_castLEEmb, prefixWeightProduct]
  constructor
  · rw [← hp]
    unfold elementarySubsetSum
    exact Finset.single_le_sum (f := fun A : Finset (Fin m) => ∏ b ∈ A, w b)
      (fun A _ => Finset.prod_nonneg (fun b _ => hw b))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩)
  · unfold elementarySubsetSum
    calc
      _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard K,
          prefixWeightProduct w K hK := by
        apply Finset.sum_le_sum
        intro A hA
        exact subset_product_le_prefix hw hMono hK A (Finset.mem_powersetCard.mp hA).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem elementarySubsetSum_eq_zero_of_prefix_zero {m K : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hMono : Antitone w) (hK : K ≤ m)
    (hZero : prefixWeightProduct w K hK = 0) : elementarySubsetSum w K = 0 := by
  have hb := elementarySubsetSum_bounds hw hMono hK
  rw [hZero, mul_zero] at hb
  exact le_antisymm hb.2 hb.1

theorem elementarySubsetSum_two_pow_bound {m K : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hMono : Antitone w) (hK : K ≤ m) :
    elementarySubsetSum w K ≤ (2 : ℝ) ^ m * prefixWeightProduct w K hK := by
  apply (elementarySubsetSum_bounds hw hMono hK).2.trans
  apply mul_le_mul_of_nonneg_right _ (prefixWeightProduct_nonneg hw hK)
  exact_mod_cast Nat.choose_le_two_pow m K

theorem elementarySubsetSum_log_error {m K : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hMono : Antitone w) (hK : K ≤ m)
    (hPos : 0 < prefixWeightProduct w K hK) :
    0 ≤ Real.log (elementarySubsetSum w K) - Real.log (prefixWeightProduct w K hK) ∧
      Real.log (elementarySubsetSum w K) - Real.log (prefixWeightProduct w K hK) ≤
        (m : ℝ) * Real.log 2 := by
  have hb := elementarySubsetSum_bounds hw hMono hK
  have hE := hPos.trans_le hb.1
  have hlo := Real.log_le_log hPos hb.1
  have hhi := Real.log_le_log hE (elementarySubsetSum_two_pow_bound hw hMono hK)
  rw [Real.log_mul (by positivity) hPos.ne', Real.log_pow] at hhi
  constructor <;> linarith

end EllipticLaw.Section5
