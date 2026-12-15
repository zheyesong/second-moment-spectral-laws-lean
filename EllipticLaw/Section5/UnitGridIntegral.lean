module

public import EllipticLaw.Section5.UnitGridSampling

/-! # The exact Lebesgue integral of a finite left-grid step function -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Fin.NatCast
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def unitGridCell (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  Ico (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ))

theorem unitGridCell_subset_unit (n : ℕ) (i : Fin (n + 1)) :
    unitGridCell n i ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ⟨(by positivity : (0 : ℝ) ≤ i.val / (n + 1 : ℝ)).trans hx.1, hx.2.trans_le ?_⟩
  apply (div_le_one hN).mpr
  have h := Nat.succ_le_of_lt i.isLt
  exact_mod_cast h

theorem unitGridCell_iff_index (n : ℕ) (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x ∈ unitGridCell n i ↔ unitGridIndex n x = i := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hArg : 0 ≤ (n + 1 : ℝ) * x := mul_nonneg hN.le hx.1
  have hEq : unitGridIndex n x = i ↔ Nat.floor ((n + 1 : ℝ) * x) = i.val := by
    rw [Fin.ext_iff, unitGridIndex_val n hx]
  rw [hEq, Nat.floor_eq_iff hArg]
  change i.val / (n + 1 : ℝ) ≤ x ∧ x < (i.val + 1) / (n + 1 : ℝ) ↔ _
  rw [div_le_iff₀ hN, lt_div_iff₀ hN]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem unitGridCell_integral_indicator (n : ℕ) (i : Fin (n + 1)) (c : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, (unitGridCell n i).indicator (fun _ => c) x) = c / (n + 1 : ℝ) := by
  have hMeas : MeasurableSet (unitGridCell n i) := measurableSet_Ico
  rw [integral_indicator hMeas, Measure.restrict_restrict_of_subset (unitGridCell_subset_unit n i),
    integral_const, smul_eq_mul]
  have hWidth : (i.val + 1) / (n + 1 : ℝ) - i.val / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) := by ring
  simp only [Measure.real, Measure.restrict_apply_univ]
  rw [unitGridCell, Real.volume_Ico, hWidth, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem unitGridStep_integral (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∫ x in Ico (0 : ℝ) 1, unitGridStep n v x) = (∑ i, v i) / (n + 1 : ℝ) := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hEq (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      unitGridStep n v x = ∑ i : Fin (n + 1), (unitGridCell n i).indicator (fun _ => v i) x := by
    have hTerm (i : Fin (n + 1)) : (unitGridCell n i).indicator (fun _ => v i) x =
        if unitGridIndex n x = i then v i else 0 := by
      change (if x ∈ unitGridCell n i then v i else 0) = _
      by_cases hi : unitGridIndex n x = i
      · rw [if_pos hi, if_pos ((unitGridCell_iff_index n i hx).mpr hi)]
      · rw [if_neg hi, if_neg (fun h => hi ((unitGridCell_iff_index n i hx).mp h))]
    simp_rw [hTerm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  have hi (i : Fin (n + 1)) : Integrable ((unitGridCell n i).indicator (fun _ => v i)) μ :=
    (integrable_const _).indicator measurableSet_Ico
  calc
    _ = ∫ x in Ico (0 : ℝ) 1, ∑ i : Fin (n + 1), (unitGridCell n i).indicator (fun _ => v i) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact hEq x hx
    _ = ∑ i : Fin (n + 1), ∫ x in Ico (0 : ℝ) 1, (unitGridCell n i).indicator (fun _ => v i) x :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = (∑ i, v i) / (n + 1 : ℝ) := by simp_rw [unitGridCell_integral_indicator]; rw [Finset.sum_div]

end EllipticLaw.Section5
