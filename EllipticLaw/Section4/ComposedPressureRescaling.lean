module

public import EllipticLaw.Section4.PressureComparisonTightness

/-! # Combining a supplied profile rescaling with the proved row/column normalization -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def PressureRescaling.prepend (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (D : PressureRescaling (S.rescale r c))
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n)))) : PressureRescaling S where
  row := fun n => r n + D.row n
  col := fun n => c n + D.col n
  row_nonneg := fun n i => add_nonneg (hr n i) (D.row_nonneg n i)
  col_nonneg := fun n i => add_nonneg (hc n i) (D.col_nonneg n i)
  bound := D.bound
  bound_pos := D.bound_pos
  row_bound := fun n i => by
    rw [← rescaleProfile_comp]
    exact D.row_bound n i
  col_bound := fun n j => by
    rw [← rescaleProfile_comp]
    exact D.col_bound n j
  diffuse := by
    obtain ⟨ε, hε, hlim⟩ := D.diffuse
    refine ⟨ε, ?_, hlim⟩
    intro n i j
    have hh := hε n i j
    change rescaleProfile (rescaleProfile (S.S n) (r n) (c n)) (D.row n) (D.col n) i j ≤ ε n at hh
    rw [rescaleProfile_comp] at hh
    exact hh
  cost_bounded := by
    obtain ⟨B, hB⟩ := hCost
    obtain ⟨C, hC⟩ := D.cost_bounded
    refine ⟨B + C, ?_⟩
    rintro _ ⟨n, rfl⟩
    change rescalingCost (r n + D.row n) (c n + D.col n) ≤ B + C
    rw [rescalingCost_add]
    exact add_le_add (hB (Set.mem_range_self n)) (hC (Set.mem_range_self n))

def PressureRescaling.ofRescaledLogRows (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hLog : HasBoundedLogRowAverage (S.rescale r c))
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n)))) : PressureRescaling S :=
  PressureRescaling.prepend S r c hr hc
    (PressureRescaling.ofBoundedLogRows (S.rescale r c) hDiff hLog) hCost

def PressureRescaling.ofRescaledRowTails (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (hDiff : VanishingMaxEntry (S.rescale r c)) (hTail : HasLogarithmicRowTails (S.rescale r c))
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n)))) : PressureRescaling S :=
  PressureRescaling.ofRescaledLogRows S r c hr hc hDiff
    (row_tails_imply_bounded_log_row_average (S.rescale r c) hTail) hCost

end EllipticLaw.Section4
