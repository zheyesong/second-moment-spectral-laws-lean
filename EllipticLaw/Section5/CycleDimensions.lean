module

public import EllipticLaw.Section5.RealizingCyclePressureLimit
public import Mathlib.Data.Nat.Sqrt

/-! # Layer sizes and negligible padding in every positive dimension -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def cycleWidth (n : ℕ) : ℕ := Nat.sqrt (n + 1)
def cycleLayerCount (n : ℕ) : ℕ := (n + 1) / cycleWidth n
def cycleLength (n : ℕ) : ℕ := cycleLayerCount n - 1
def cyclePadding (n : ℕ) : ℕ := (n + 1) % cycleWidth n

theorem cycleWidth_pos (n : ℕ) : 0 < cycleWidth n := Nat.sqrt_pos.mpr (Nat.succ_pos n)

instance cycleWidth_neZero (n : ℕ) : NeZero (cycleWidth n) := ⟨Nat.ne_of_gt (cycleWidth_pos n)⟩

theorem cycleWidth_le_layerCount (n : ℕ) : cycleWidth n ≤ cycleLayerCount n := by
  rw [cycleLayerCount, Nat.le_div_iff_mul_le (cycleWidth_pos n)]
  exact Nat.sqrt_le (n + 1)

theorem cycleLayerCount_pos (n : ℕ) : 0 < cycleLayerCount n :=
  (cycleWidth_pos n).trans_le (cycleWidth_le_layerCount n)

theorem cycleLength_add_one (n : ℕ) : cycleLength n + 1 = cycleLayerCount n :=
  Nat.sub_add_cancel (cycleLayerCount_pos n)

theorem cycle_dimension_identity (n : ℕ) :
    (cycleLength n + 1) * cycleWidth n + cyclePadding n = n + 1 := by
  rw [cycleLength_add_one, cycleLayerCount, cyclePadding, Nat.mul_comm]
  exact Nat.div_add_mod (n + 1) (cycleWidth n)

theorem cycleWidth_tendsto : Tendsto cycleWidth atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (B * B)] with n hn
  exact Nat.le_sqrt.mpr (hn.trans (Nat.le_succ n))

theorem cycleLength_tendsto : Tendsto cycleLength atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [cycleWidth_tendsto.eventually (eventually_ge_atTop (B + 1))] with n hn
  have hh := cycleWidth_le_layerCount n
  dsimp only [cycleLength]
  omega

theorem cyclePadding_ratio_bounds (n : ℕ) :
    0 ≤ (cyclePadding n : ℝ) / (n + 1 : ℝ) ∧
      (cyclePadding n : ℝ) / (n + 1 : ℝ) ≤ 1 / (cycleWidth n : ℝ) := by
  have hw : (0 : ℝ) < cycleWidth n := Nat.cast_pos.mpr (cycleWidth_pos n)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hRem : (cyclePadding n : ℝ) ≤ cycleWidth n := by
    exact_mod_cast (Nat.mod_lt (n + 1) (cycleWidth_pos n)).le
  have hSq : (cycleWidth n : ℝ) * cycleWidth n ≤ n + 1 := by
    exact_mod_cast Nat.sqrt_le (n + 1)
  constructor
  · positivity
  · apply (div_le_div_iff₀ hn hw).mpr
    nlinarith

theorem cyclePadding_ratio_tendsto :
    Tendsto (fun n => (cyclePadding n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0) :=
  squeeze_zero (fun n => (cyclePadding_ratio_bounds n).1)
    (fun n => (cyclePadding_ratio_bounds n).2)
    ((tendsto_natCast_atTop_atTop.comp cycleWidth_tendsto).const_div_atTop (1 : ℝ))

end EllipticLaw.Section5
