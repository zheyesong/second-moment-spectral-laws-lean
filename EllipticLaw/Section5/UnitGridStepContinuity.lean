module

public import EllipticLaw.Section5.UnitGridIntegral

/-! # Grid step functions are continuous away from their finite sets of endpoints -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem unitGridStep_continuousAt (n : ℕ) (v : Fin (n + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1)
    (hNe : x ≠ (unitGridIndex n x).val / (n + 1 : ℝ)) : ContinuousAt (unitGridStep n v) x := by
  let i := unitGridIndex n x
  have hCell : x ∈ unitGridCell n i := (unitGridCell_iff_index n i hx).mpr rfl
  have hLo : i.val / (n + 1 : ℝ) < x := lt_of_le_of_ne hCell.1 hNe.symm
  have hEq : (unitGridStep n v) =ᶠ[nhds x] fun _ => v i := by
    filter_upwards [eventually_gt_nhds hLo, eventually_lt_nhds hCell.2] with y hyLo hyHi
    have hyCell : y ∈ unitGridCell n i := ⟨hyLo.le, hyHi⟩
    have hy := unitGridCell_subset_unit n i hyCell
    have hIndex := (unitGridCell_iff_index n i hy).mp hyCell
    simp only [unitGridStep, hIndex]
  apply (tendsto_congr' hEq).mpr
  exact tendsto_const_nhds

theorem unitGridStep_ae_continuous (n : ℕ) (v : Fin (n + 1) → ℝ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt (unitGridStep n v) x := by
  have hNe : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)),
      ∀ i : Fin (n + 1), x ≠ i.val / (n + 1 : ℝ) := by
    apply ae_all_iff.mpr
    intro i
    exact ae_restrict_of_ae (Measure.ae_ne volume _)
  filter_upwards [ae_restrict_mem measurableSet_Ico, hNe] with x hx hne
  exact unitGridStep_continuousAt n v hx (hne _)

end EllipticLaw.Section5
