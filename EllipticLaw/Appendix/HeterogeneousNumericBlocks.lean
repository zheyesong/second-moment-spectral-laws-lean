module

public import EllipticLaw.Appendix.HeterogeneousStarLaw
public import EllipticLaw.Appendix.SupportNumericStarBlocks

/-! # Uniform projection bounds for heterogeneous groups of star blocks -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def heterogeneousNumericBlockLaw {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) (b : Option ι) : Measure (Coordinates (starNumericDimension P D b)) :=
  Measure.map (starNumericBlockEquiv P D b) (heterogeneousBlockMeasure F b)

instance heterogeneousNumericBlockLaw_probability {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) (b : Option ι) : IsProbabilityMeasure (heterogeneousNumericBlockLaw F b) := by
  unfold heterogeneousNumericBlockLaw
  exact (Measure.isProbabilityMeasure_map_iff (starNumericBlockEquiv P D b).measurable.aemeasurable).mpr inferInstance

theorem heterogeneousNumericBlockLaw_none {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) : heterogeneousNumericBlockLaw F none=(F none).diagonalMeasure := by
  change Measure.map id (F none).diagonalMeasure=(F none).diagonalMeasure
  exact Measure.map_id

theorem heterogeneousNumericBlockLaw_some {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) (j : ι) :
    heterogeneousNumericBlockLaw F (some j)=(F (some j)).pairMeasure := by
  change Measure.map id (F (some j)).pairMeasure=(F (some j)).pairMeasure
  exact Measure.map_id

theorem heterogeneousNumericBlocks_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    {ι : Type*} [Fintype ι] (F : HeterogeneousStarLaw P D ι) :
    MeasurePreserving (starNumericBlocksEquiv P D (ι := ι))
      (Measure.pi (heterogeneousBlockMeasure F)) (Measure.pi (heterogeneousNumericBlockLaw F)) := by
  refine ⟨(starNumericBlocksEquiv P D).measurable,?_⟩
  exact Measure.pi_map_pi (fun b => (starNumericBlockEquiv P D b).measurable.aemeasurable)

theorem heterogeneousNumericBlockLaw_bounds {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) {B : ℝ≥0} {M : ℝ} (hF : HasHeterogeneousStarEnvelope F B M)
    (b : Option ι) :
    heterogeneousNumericBlockLaw F b ≤ (B:ℝ≥0∞) • volume ∧
      MemLp (fun x : Coordinates (starNumericDimension P D b) => x) 2 (heterogeneousNumericBlockLaw F b) ∧
      (∫ x : Coordinates (starNumericDimension P D b), ‖x‖^2 ∂heterogeneousNumericBlockLaw F b) ≤
        supportCoordinateMomentBound P D := by
  cases b with
  | none =>
    rw [heterogeneousNumericBlockLaw_none]
    exact ⟨hF.1,(F none).diagonalCoordinates_memLp,
      (F none).diagonal_norm_square_bound.trans (le_max_right _ _)⟩
  | some j =>
    rw [heterogeneousNumericBlockLaw_some]
    exact ⟨(hF.2 j).1,(F (some j)).pairCoordinates_memLp,
      (F (some j)).pair_norm_square_bound.trans (le_max_left _ _)⟩

theorem heterogeneous_group_projection_smallBall (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B M → ∀ f : κ → Option ι,
      ∀ l : Fin (blockCoordinateCount (fun i => starNumericDimension P D (f i))) → ℂ,
      coefficientEnergy l=1 → ∀ w : ℂ,
      HasPowerSmallBall
        (concatenatedCoordinateLaw (fun i => starNumericDimension P D (f i))
          (fun i => heterogeneousNumericBlockLaw F (f i)))
        (fun x => coordinateLinearForm l (fun j => x j)-w) C (2/7) := by
  obtain ⟨A,hA,hProjection⟩ := concatenated_coordinate_powerSmallBall (D := B)
    (supportCoordinateMomentBound_nonneg P D)
  refine ⟨max A 1,le_max_right _ _,?_⟩
  intro ι κ _ _ F hF f l hl w
  have hh := hProjection (fun i => starNumericDimension P D (f i))
    (fun i => starNumericDimension_pos P D (f i)) (fun i => starNumericDimension_le_four P D (f i))
    (fun i => heterogeneousNumericBlockLaw F (f i))
    (fun i => (heterogeneousNumericBlockLaw_bounds F hF (f i)).1)
    (fun i => (heterogeneousNumericBlockLaw_bounds F hF (f i)).2.1)
    (fun i => (heterogeneousNumericBlockLaw_bounds F hF (f i)).2.2) l hl w
  exact hh.mono_constant (le_max_left A 1)

end EllipticLaw
