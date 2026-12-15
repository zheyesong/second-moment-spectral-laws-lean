module

public import EllipticLaw.Appendix.SupportLawEnvelope
public import EllipticLaw.Appendix.NumericStarBlocks

/-! # Uniform linear concentration for arbitrary laws in a common support envelope -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def supportNumericBlockLaw {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)
    {ι : Type*} (b : Option ι) : Measure (Coordinates (starNumericDimension P D b)) :=
  Measure.map (starNumericBlockEquiv P D b) (L.blockMeasure b)

instance supportNumericBlockLaw_probability {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)
    {ι : Type*} (b : Option ι) : IsProbabilityMeasure (supportNumericBlockLaw L b) := by
  unfold supportNumericBlockLaw
  exact (Measure.isProbabilityMeasure_map_iff (starNumericBlockEquiv P D b).measurable.aemeasurable).mpr inferInstance

theorem supportNumericBlockLaw_none {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)
    (ι : Type*) : supportNumericBlockLaw L (none : Option ι)=L.diagonalMeasure := by
  change Measure.map id L.diagonalMeasure=L.diagonalMeasure
  exact Measure.map_id

theorem supportNumericBlockLaw_some {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)
    {ι : Type*} (j : ι) : supportNumericBlockLaw L (some j)=L.pairMeasure := by
  change Measure.map id L.pairMeasure=L.pairMeasure
  exact Measure.map_id

theorem supportNumericBlocks_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) {ι : Type*} [Fintype ι] :
    MeasurePreserving (starNumericBlocksEquiv P D (ι := ι))
      (Measure.pi L.blockMeasure) (Measure.pi (supportNumericBlockLaw L)) := by
  refine ⟨(starNumericBlocksEquiv P D).measurable,?_⟩
  exact Measure.pi_map_pi (fun b => (starNumericBlockEquiv P D b).measurable.aemeasurable)

def supportCoordinateMomentBound (P : PairLaw) (D : DiagonalLaw) : ℝ :=
  max (2*P.coordinateControl) D.coordinateControl

theorem supportCoordinateMomentBound_nonneg (P : PairLaw) (D : DiagonalLaw) :
    0 ≤ supportCoordinateMomentBound P D :=
  (mul_nonneg (by norm_num) P.coordinateControl_nonneg).trans (le_max_left _ _)

theorem supportNumericBlockLaw_bounds {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)
    {B : ℝ≥0} {M : ℝ} (hL : HasStarLawEnvelope L B M) {ι : Type*} (b : Option ι) :
    supportNumericBlockLaw L b ≤ (B:ℝ≥0∞) • volume ∧
      MemLp (fun x : Coordinates (starNumericDimension P D b) => x) 2 (supportNumericBlockLaw L b) ∧
      (∫ x : Coordinates (starNumericDimension P D b), ‖x‖^2 ∂supportNumericBlockLaw L b) ≤
        supportCoordinateMomentBound P D := by
  cases b with
  | none =>
    rw [supportNumericBlockLaw_none]
    exact ⟨hL.2.1,L.diagonalCoordinates_memLp,L.diagonal_norm_square_bound.trans (le_max_right _ _)⟩
  | some j =>
    rw [supportNumericBlockLaw_some]
    exact ⟨hL.1,L.pairCoordinates_memLp,L.pair_norm_square_bound.trans (le_max_left _ _)⟩

theorem supportNumeric_group_projection_smallBall (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (L : StarSupportLaw P D), HasStarLawEnvelope L B M → ∀ f : κ → Option ι,
      ∀ l : Fin (blockCoordinateCount (fun i => starNumericDimension P D (f i))) → ℂ,
      coefficientEnergy l=1 → ∀ w : ℂ,
      HasPowerSmallBall
        (concatenatedCoordinateLaw (fun i => starNumericDimension P D (f i))
          (fun i => supportNumericBlockLaw L (f i)))
        (fun x => coordinateLinearForm l (fun j => x j)-w) C (2/7) := by
  obtain ⟨A,hA,hProjection⟩ := concatenated_coordinate_powerSmallBall (D := B)
    (supportCoordinateMomentBound_nonneg P D)
  refine ⟨max A 1,le_max_right _ _,?_⟩
  intro ι κ _ _ L hL f l hl w
  have hh := hProjection (fun i => starNumericDimension P D (f i))
    (fun i => starNumericDimension_pos P D (f i)) (fun i => starNumericDimension_le_four P D (f i))
    (fun i => supportNumericBlockLaw L (f i))
    (fun i => (supportNumericBlockLaw_bounds L hL (f i)).1)
    (fun i => (supportNumericBlockLaw_bounds L hL (f i)).2.1)
    (fun i => (supportNumericBlockLaw_bounds L hL (f i)).2.2) l hl w
  exact hh.mono_constant (le_max_left A 1)

end EllipticLaw
