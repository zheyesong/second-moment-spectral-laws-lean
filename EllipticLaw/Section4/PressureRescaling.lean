module

public import EllipticLaw.Section4.AlmostSureLocalPressure

/-! # The bounded-cost diffuse rescaling hypothesis in Proposition 4.3 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

/-- Concrete profile data, with no analytic comparison conclusion included. -/
structure PressureRescaling (S : GeneralProfileSequence) where
  row : (n : ℕ) → Fin (n + 1) → ℝ
  col : (n : ℕ) → Fin (n + 1) → ℝ
  row_nonneg : ∀ n i, 0 ≤ row n i
  col_nonneg : ∀ n i, 0 ≤ col n i
  bound : ℝ
  bound_pos : 0 < bound
  row_bound : ∀ n i, ∑ j, rescaleProfile (S.S n) (row n) (col n) i j ≤ bound
  col_bound : ∀ n j, ∑ i, rescaleProfile (S.S n) (row n) (col n) i j ≤ bound
  diffuse : VanishingMaxEntry (S.rescale row col)
  cost_bounded : BddAbove (Set.range (fun n => rescalingCost (row n) (col n)))

def PressureRescaling.ofBoundedSums (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S)
    {M : ℝ} (hM : 0 < M) (hrow : ∀ n i, ∑ j, S.S n i j ≤ M)
    (hcol : ∀ n j, ∑ i, S.S n i j ≤ M) : PressureRescaling S where
  row := fun _ _ => 0
  col := fun _ _ => 0
  row_nonneg := fun _ _ => le_rfl
  col_nonneg := fun _ _ => le_rfl
  bound := M
  bound_pos := hM
  row_bound := fun n i => by simpa [rescaleProfile] using hrow n i
  col_bound := fun n j => by simpa [rescaleProfile] using hcol n j
  diffuse := vanishingMaxEntry_rescale S hDiff _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  cost_bounded := ⟨0, by rintro _ ⟨n, rfl⟩; simp [rescalingCost, rescalingTotal]⟩

def PressureRescaling.ofBoundedLogRows (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S)
    (hLog : HasBoundedLogRowAverage S) : PressureRescaling S where
  row := fun n => rowLogReduction (S.S n)
  col := fun n => columnLogReduction (rowNormalize (S.S n))
  row_nonneg := fun n => rowLogReduction_nonneg _ (S.nonneg n)
  col_nonneg := fun n => columnLogReduction_nonneg _ (rowNormalize_nonneg _ (S.nonneg n))
  bound := 1
  bound_pos := zero_lt_one
  row_bound := fun n i => by
    rw [← boundedNormalize_eq_rescale]
    exact boundedNormalize_row_sum_le_one _ (S.nonneg n) i
  col_bound := fun n j => by
    rw [← boundedNormalize_eq_rescale]
    exact boundedNormalize_column_sum_le_one _ (S.nonneg n) j
  diffuse := vanishingMaxEntry_rescale S hDiff _ _
    (fun n => rowLogReduction_nonneg _ (S.nonneg n))
    (fun n => columnLogReduction_nonneg _ (rowNormalize_nonneg _ (S.nonneg n)))
  cost_bounded := by
    obtain ⟨B, hB⟩ := hLog
    refine ⟨B + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hh := bounded_normalization_cost_bound (S.S n) (S.nonneg n)
    have hb := hB (Set.mem_range_self n)
    simp only [averageLogRows, one_pow, div_one] at hb
    exact hh.trans (add_le_add hb (le_refl 1))

def PressureRescaling.ofLogRowTails (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S)
    (hTail : HasLogarithmicRowTails S) : PressureRescaling S :=
  PressureRescaling.ofBoundedLogRows S hDiff (row_tails_imply_bounded_log_row_average S hTail)

end EllipticLaw.Section4
