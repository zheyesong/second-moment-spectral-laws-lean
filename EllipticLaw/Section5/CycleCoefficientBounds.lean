module

public import EllipticLaw.Section5.CycleFallingExpansion
public import EllipticLaw.Section5.SortedSubsetProducts
public import EllipticLaw.Section5.FactorialPressureBounds
public import EllipticLaw.Section5.CycleMidpoints

/-! # Uniform coefficient bounds after cancellation of midpoint weights -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} [NeZero m]

theorem prefix_midpoint_product_eq (K : ℕ) (hK : K ≤ m) :
    prefixWeightProduct (cycleMidpoint (m := m)) K hK = fallingMidpointProduct m K := by
  unfold prefixWeightProduct
  calc
    _ = ∏ i : Fin K, ((((m - i.val : ℕ) : ℝ) - 1 / 2) / m) := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.val ≤ m := (Nat.le_of_lt i.isLt).trans hK
      simp only [cycleMidpoint, Fin.val_castLE, Nat.cast_sub hi]
      field_simp [show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne m)]
      <;> ring
    _ = _ := Fin.prod_univ_eq_prod_range
      (fun j : ℕ => ((((m - j : ℕ) : ℝ) - 1 / 2) / m)) K

theorem prefix_midpoint_weight_cancellation (a : Fin m → ℝ) (L K : ℕ) (hK : K ≤ m) :
    (fallingMidpointProduct m K) ^ L *
      prefixWeightProduct (fun j => (a j / cycleMidpoint j) ^ L) K hK =
        prefixWeightProduct (fun j => a j ^ L) K hK := by
  rw [← prefix_midpoint_product_eq K hK]
  unfold prefixWeightProduct
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow]
  congr 1
  exact mul_div_cancel₀ _ (cycleMidpoint_mem _).1.ne'

def midpointCycleCoefficient (a : Fin m → ℝ) (L K : ℕ) : ℝ :=
  ((Nat.descFactorial m K : ℝ) / (m : ℝ) ^ K) ^ L *
    ((Nat.factorial K : ℝ) / (m : ℝ) ^ K) *
      elementarySubsetSum (fun j => (a j / cycleMidpoint j) ^ L) K

theorem normalized_factorial_exp_lower {k : ℕ} (hk : k ≤ m) :
    Real.exp (-(m : ℝ)) ≤ (Nat.factorial k : ℝ) / (m : ℝ) ^ k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hh := Real.exp_le_exp.mpr (normalized_factorial_log_bounds hm hk).1
  rwa [Real.exp_log (normalized_factorial_pos hm)] at hh

theorem midpoint_cycle_coefficient_prefix_bounds (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hRatio : Antitone (fun j => a j / cycleMidpoint j)) (L K : ℕ) (hK : K ≤ m) :
    Real.exp (-(m : ℝ)) * prefixWeightProduct (fun j => a j ^ L) K hK ≤
        midpointCycleCoefficient a L K ∧
      midpointCycleCoefficient a L K ≤ (m + 1 : ℝ) ^ L * (2 : ℝ) ^ m *
        prefixWeightProduct (fun j => a j ^ L) K hK := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let w : Fin m → ℝ := fun j => (a j / cycleMidpoint j) ^ L
  have hw : ∀ j, 0 ≤ w j := fun j => pow_nonneg (div_nonneg (ha j) (cycleMidpoint_mem j).1.le) _
  have hMono : Antitone w := fun i j hij => pow_le_pow_left₀
    (div_nonneg (ha j) (cycleMidpoint_mem j).1.le) (hRatio hij) L
  have he := elementarySubsetSum_bounds hw hMono hK
  have heUp := elementarySubsetSum_two_pow_bound hw hMono hK
  have hp : 0 ≤ fallingMidpointProduct m K := (fallingMidpointProduct_pos hm hK).le
  have hd := falling_endpoint_midpoint_product_bounds hm hK
  have hd0 : 0 ≤ fallingEndpointProduct m K := hp.trans hd.1
  have hwP : 0 ≤ prefixWeightProduct w K hK := prefixWeightProduct_nonneg hw hK
  have he0 : 0 ≤ elementarySubsetSum w K := hwP.trans he.1
  have hf0 := (normalized_factorial_pos (k := K) hm).le
  have hCan : fallingMidpointProduct m K ^ L * prefixWeightProduct w K hK =
      prefixWeightProduct (fun j => a j ^ L) K hK := prefix_midpoint_weight_cancellation a L K hK
  unfold midpointCycleCoefficient
  rw [← fallingEndpointProduct_eq_descFactorial]
  change Real.exp (-(m : ℝ)) * _ ≤ fallingEndpointProduct m K ^ L *
      ((Nat.factorial K : ℝ) / (m : ℝ) ^ K) * elementarySubsetSum w K ∧
    fallingEndpointProduct m K ^ L * ((Nat.factorial K : ℝ) / (m : ℝ) ^ K) *
      elementarySubsetSum w K ≤ _
  constructor
  · calc
      _ = fallingMidpointProduct m K ^ L * Real.exp (-(m : ℝ)) *
          prefixWeightProduct w K hK := by rw [← hCan]; ring
      _ ≤ _ := by
        gcongr
        · exact hd.1
        · exact normalized_factorial_exp_lower hK
        · exact he.1
  · calc
      _ ≤ ((m + 1 : ℝ) * fallingMidpointProduct m K) ^ L * 1 *
          ((2 : ℝ) ^ m * prefixWeightProduct w K hK) := by
        gcongr
        · exact hd.2
        · exact normalized_factorial_le_one hm hK
      _ = _ := by rw [mul_pow, mul_one, ← hCan]; ring

theorem midpoint_cycle_coefficient_elementary_bounds (a : Fin m → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hMono : Antitone a)
    (hRatio : Antitone (fun j => a j / cycleMidpoint j)) (L K : ℕ) (hK : K ≤ m) :
    Real.exp (-(m : ℝ)) * elementarySubsetSum (fun j => a j ^ L) K ≤
        (2 : ℝ) ^ m * midpointCycleCoefficient a L K ∧
      midpointCycleCoefficient a L K ≤ (m + 1 : ℝ) ^ L * (2 : ℝ) ^ m *
        elementarySubsetSum (fun j => a j ^ L) K := by
  have hPow : ∀ j, 0 ≤ a j ^ L := fun j => pow_nonneg (ha j) L
  have hPowMono : Antitone (fun j => a j ^ L) :=
    fun i j hij => pow_le_pow_left₀ (ha j) (hMono hij) L
  have hPrefix := midpoint_cycle_coefficient_prefix_bounds a ha hRatio L K hK
  have hElem := elementarySubsetSum_bounds hPow hPowMono hK
  constructor
  · calc
      _ ≤ Real.exp (-(m : ℝ)) * ((2 : ℝ) ^ m *
          prefixWeightProduct (fun j => a j ^ L) K hK) :=
        mul_le_mul_of_nonneg_left (elementarySubsetSum_two_pow_bound hPow hPowMono hK)
          (Real.exp_pos _).le
      _ = (2 : ℝ) ^ m * (Real.exp (-(m : ℝ)) *
          prefixWeightProduct (fun j => a j ^ L) K hK) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPrefix.1 (by positivity)
  · exact hPrefix.2.trans (mul_le_mul_of_nonneg_left hElem.1 (by positivity))

end EllipticLaw.Section5
