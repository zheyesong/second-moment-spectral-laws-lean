module

public import EllipticLaw.Section5.ContinuousGridQuadrature
public import Mathlib.MeasureTheory.Function.Floor

/-! # Measurable left-grid samples and their pointwise approximation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Fin.NatCast
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def unitGridIndex (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  Fin.ofNat (n + 1) (Nat.floor ((n + 1 : ℝ) * x))

def unitGridStep (n : ℕ) (v : Fin (n + 1) → ℝ) (x : ℝ) : ℝ := v (unitGridIndex n x)

theorem unitGridStep_measurable (n : ℕ) (v : Fin (n + 1) → ℝ) : Measurable (unitGridStep n v) := by
  exact (measurable_of_countable (fun k : ℕ => v (Fin.ofNat (n + 1) k))).comp
    ((measurable_const.mul measurable_id).nat_floor)

theorem unitGridIndex_val (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (unitGridIndex n x).val = Nat.floor ((n + 1 : ℝ) * x) := by
  have hFloor : Nat.floor ((n + 1 : ℝ) * x) < n + 1 := by
    apply (Nat.floor_lt (mul_nonneg (by positivity) hx.1)).mpr
    have hMul := mul_lt_mul_of_pos_left hx.2 (show (0 : ℝ) < n + 1 by positivity)
    simpa only [mul_one, Nat.cast_add, Nat.cast_one] using hMul
  simp only [unitGridIndex, Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_eq_of_lt hFloor]

theorem unitGridPoint_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (unitGridIndex n x).val / (n + 1 : ℝ) ≤ x ∧
      x - (unitGridIndex n x).val / (n + 1 : ℝ) < 1 / (n + 1 : ℝ) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hArg : 0 ≤ (n + 1 : ℝ) * x := mul_nonneg hN.le hx.1
  have hLo := Nat.floor_le hArg
  have hHi := Nat.lt_floor_add_one ((n + 1 : ℝ) * x)
  rw [unitGridIndex_val n hx]
  constructor
  · exact (div_le_iff₀ hN).mpr (by nlinarith)
  · apply (lt_div_iff₀ hN).mpr
    have hCancel : ((Nat.floor ((n + 1 : ℝ) * x) : ℝ) / (n + 1)) * (n + 1) =
        Nat.floor ((n + 1 : ℝ) * x) := div_mul_cancel₀ _ hN.ne'
    nlinarith

theorem unitGridPoint_tendsto {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n => (unitGridIndex n x).val / (n + 1 : ℝ)) atTop (nhds x) := by
  have hDiff : Tendsto (fun n => x - (unitGridIndex n x).val / (n + 1 : ℝ)) atTop (nhds 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (unitGridPoint_bounds n hx).1)
      (fun n => (unitGridPoint_bounds n hx).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (nhds x)).sub hDiff
  simpa only [sub_sub_cancel, sub_zero] using h

theorem unitGridStep_at_continuity (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hf : ContinuousAt f x) :
    Tendsto (fun n => unitGridStep n (fun i => f (i.val / (n + 1 : ℝ))) x) atTop (nhds (f x)) :=
  hf.tendsto.comp (unitGridPoint_tendsto hx)

end EllipticLaw.Section5
