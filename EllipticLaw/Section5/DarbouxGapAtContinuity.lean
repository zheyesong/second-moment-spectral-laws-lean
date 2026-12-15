module

public import EllipticLaw.Section5.UniformDarbouxSums

/-! # The upper-minus-lower grid value tends to zero at every continuity point -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem closed_grid_cell_distance (n : ℕ) (i : Fin (n + 1)) {x y : ℝ}
    (hx : x ∈ closedUnitGridCell n i) (hy : y ∈ closedUnitGridCell n i) :
    |y - x| ≤ 1 / (n + 1 : ℝ) := by
  have hWidth : (i.val + 1) / (n + 1 : ℝ) - i.val / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) := by ring
  apply abs_le.mpr
  obtain ⟨hxL, hxU⟩ := hx
  obtain ⟨hyL, hyU⟩ := hy
  constructor <;> linarith

theorem darboux_gap_at_continuity (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hbB : ∀ x, b x ≤ B) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hc : ContinuousAt b x) :
    Tendsto (fun n => upperDarbouxValue b n (unitGridIndex n x) -
      lowerDarbouxValue b n (unitGridIndex n x)) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hc (ε / 4) (by positivity)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)] with n hn
  let i := unitGridIndex n x
  have hCell : x ∈ closedUnitGridCell n i := by
    have h := (unitGridCell_iff_index n i hx).mpr rfl
    exact ⟨h.1, h.2.le⟩
  have hAll (y : ℝ) (hy : y ∈ closedUnitGridCell n i) : |b y - b x| < ε / 4 := by
    apply hNear
    rw [Real.dist_eq]
    exact (closed_grid_cell_distance n i hCell hy).trans_lt hn
  have hNe : (b '' closedUnitGridCell n i).Nonempty := ⟨b x, ⟨x, hCell, rfl⟩⟩
  have hUpper : upperDarbouxValue b n i ≤ b x + ε / 4 := by
    apply csSup_le hNe
    rintro _ ⟨y, hy, rfl⟩
    have h := (abs_lt.mp (hAll y hy)).2
    linarith
  have hLower : b x - ε / 4 ≤ lowerDarbouxValue b n i := by
    apply le_csInf hNe
    rintro _ ⟨y, hy, rfl⟩
    have h := (abs_lt.mp (hAll y hy)).1
    linarith
  have hNonneg := (darboux_cell_bounds b hb hbB n i).2.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hNonneg)]
  linarith

end EllipticLaw.Section5
