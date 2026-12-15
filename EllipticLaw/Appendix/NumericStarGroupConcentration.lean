module

public import EllipticLaw.Appendix.NumericStarBlocks

/-! # One projection constant for every possible concatenated group of star blocks -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem numericStar_group_projection_smallBall (P : PairLaw) (D : DiagonalLaw) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (m : Option ℕ) (f : κ → Option ι),
      ∀ l : Fin (blockCoordinateCount (fun i => starNumericDimension P D (f i))) → ℂ,
      coefficientEnergy l = 1 → ∀ w : ℂ,
      HasPowerSmallBall
        (concatenatedCoordinateLaw (fun i => starNumericDimension P D (f i))
          (fun i => starNumericBlockLaw P D m (f i)))
        (fun x => coordinateLinearForm l (fun j => x j)-w) C (2/7) := by
  obtain ⟨B,M,hM,hBounds⟩ := starNumericBlockLaw_uniform_bounds P D
  obtain ⟨A,hA,hProjection⟩ := concatenated_coordinate_powerSmallBall (D := B) hM
  refine ⟨max A 1,le_max_right _ _,?_⟩
  intro ι κ _ _ m f l hl w
  have hh := hProjection (fun i => starNumericDimension P D (f i))
    (fun i => starNumericDimension_pos P D (f i)) (fun i => starNumericDimension_le_four P D (f i))
    (fun i => starNumericBlockLaw P D m (f i))
    (fun i => (hBounds m (f i)).1) (fun i => (hBounds m (f i)).2.1)
    (fun i => (hBounds m (f i)).2.2) l hl w
  exact hh.mono_constant (le_max_left A 1)

end EllipticLaw
