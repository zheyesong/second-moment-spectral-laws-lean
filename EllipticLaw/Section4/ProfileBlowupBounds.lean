module

public import EllipticLaw.Section4.DysonProfileBlowup
public import EllipticLaw.Section4.LogarithmicRowTails
public import EllipticLaw.Section4.PermanentPressureUpper
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Site replication preserves row masses and moments and makes entries diffuse -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype β] [DecidableEq β] [Nonempty β]

theorem rowVarianceSum_profileBlowup (S : Profile ι) (i : ι × β) :
    rowVarianceSum (profileBlowup S β) i = rowVarianceSum S i.1 := by
  simpa only [mul_one, rowVarianceSum] using profileBlowup_mul_lift S (fun _ => 1) i

theorem diagonalMeanSquare_profileBlowup (a : ι → ℂ) :
    diagonalMeanSquare (fun p : ι × β => a p.1) = diagonalMeanSquare a := by
  unfold diagonalMeanSquare
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem averageLogRows_profileBlowup (S : Profile ι) (r : ℝ) :
    averageLogRows (profileBlowup S β) r = averageLogRows S r := by
  unfold averageLogRows
  simp only [rowVarianceSum_profileBlowup, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem profileBlowup_entry_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i j : ι × β) :
    profileBlowup S β i j ≤ dysonProfileMass S / (Fintype.card β : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => hS i.1 j) (Finset.mem_univ j.1)).trans
    (dysonProfileMass_row S hS i.1)

theorem profileBlowup_diffuse (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ι × Fin (n + 1), profileBlowup S (Fin (n + 1)) i j ≤ ε := by
  have hlim : Tendsto (fun n : ℕ => dysonProfileMass S / (n + 1 : ℝ)) atTop (nhds 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (dysonProfileMass S)
  filter_upwards [hlim.eventually (eventually_lt_nhds hε)] with n hn
  intro i j
  have h := profileBlowup_entry_le S hS i j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  exact h.trans hn.le

end EllipticLaw.Section4
