module

public import EllipticLaw.Appendix.HeterogeneousNumericBlocks
public import EllipticLaw.Appendix.ConcatenatedThirdMoments

/-! # Improved projections for heterogeneous groups of star blocks -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_group_projection_improvedSmallBall (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B M → ∀ f : κ → Option ι,
      ∀ l : Fin (blockCoordinateCount (fun i => starNumericDimension P D (f i))) → ℂ,
      coefficientEnergy l=1 → ∀ w : ℂ,
      HasPowerSmallBall
        (concatenatedCoordinateLaw (fun i => starNumericDimension P D (f i))
          (fun i => heterogeneousNumericBlockLaw F (f i)))
        (fun x => coordinateLinearForm l (fun j => x j)-w) C (3/8) := by
  obtain ⟨A,hA,hProjection⟩ := concatenated_coordinate_improvedPowerSmallBall (D := B)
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
