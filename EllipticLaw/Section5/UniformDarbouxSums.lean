module

public import EllipticLaw.Section5.UnitGridStepContinuity
public import EllipticLaw.Section5.DarbouxContinuityCriterion

/-! # Riemann integrability expressed by uniform-partition Darboux sums

The predicate below is the vanishing difference of the upper and lower Darboux sums
on the closed cells of the uniform partitions of [0,1]. It does not contain a
continuity or measurability assumption on the envelope.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def closedUnitGridCell (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  Icc (i.val / (n + 1 : ℝ)) ((i.val + 1) / (n + 1 : ℝ))

def lowerDarbouxValue (b : ℝ → ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  sInf (b '' closedUnitGridCell n i)

def upperDarbouxValue (b : ℝ → ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  sSup (b '' closedUnitGridCell n i)

def UniformDarbouxIntegrable (b : ℝ → ℝ) : Prop :=
  Tendsto (fun n => (∑ i : Fin (n + 1), (upperDarbouxValue b n i - lowerDarbouxValue b n i)) /
    (n + 1 : ℝ)) atTop (nhds 0)

theorem closedUnitGridCell_left_mem (n : ℕ) (i : Fin (n + 1)) :
    i.val / (n + 1 : ℝ) ∈ closedUnitGridCell n i := by
  refine ⟨le_refl _, ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem darboux_cell_bounds (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) {B : ℝ} (hbB : ∀ x, b x ≤ B)
    (n : ℕ) (i : Fin (n + 1)) :
    0 ≤ lowerDarbouxValue b n i ∧ lowerDarbouxValue b n i ≤ upperDarbouxValue b n i ∧
      upperDarbouxValue b n i ≤ B := by
  have hNe : (b '' closedUnitGridCell n i).Nonempty :=
    ⟨_, ⟨_, closedUnitGridCell_left_mem n i, rfl⟩⟩
  have hBelow : BddBelow (b '' closedUnitGridCell n i) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hb x⟩
  have hAbove : BddAbove (b '' closedUnitGridCell n i) :=
    ⟨B, by rintro _ ⟨x, _, rfl⟩; exact hbB x⟩
  refine ⟨le_csInf hNe (by rintro _ ⟨x, _, rfl⟩; exact hb x), ?_,
    csSup_le hNe (by rintro _ ⟨x, _, rfl⟩; exact hbB x)⟩
  exact (csInf_le hBelow ⟨_, closedUnitGridCell_left_mem n i, rfl⟩).trans
    (le_csSup hAbove ⟨_, closedUnitGridCell_left_mem n i, rfl⟩)

theorem darboux_cell_sandwich (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) {B : ℝ} (hbB : ∀ x, b x ≤ B)
    (n : ℕ) (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ closedUnitGridCell n i) :
    lowerDarbouxValue b n i ≤ b x ∧ b x ≤ upperDarbouxValue b n i := by
  have hBelow : BddBelow (b '' closedUnitGridCell n i) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hb x⟩
  have hAbove : BddAbove (b '' closedUnitGridCell n i) :=
    ⟨B, by rintro _ ⟨x, _, rfl⟩; exact hbB x⟩
  exact ⟨csInf_le hBelow ⟨x, hx, rfl⟩, le_csSup hAbove ⟨x, hx, rfl⟩⟩

theorem darboux_step_sandwich (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) {B : ℝ} (hbB : ∀ x, b x ≤ B)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    unitGridStep n (lowerDarbouxValue b n) x ≤ b x ∧ b x ≤ unitGridStep n (upperDarbouxValue b n) x := by
  apply darboux_cell_sandwich b hb hbB n (unitGridIndex n x)
  have hCell := (unitGridCell_iff_index n (unitGridIndex n x) hx).mpr rfl
  exact ⟨hCell.1, hCell.2.le⟩

end EllipticLaw.Section5
