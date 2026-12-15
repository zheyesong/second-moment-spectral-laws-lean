module

public import EllipticLaw.Appendix.SmallBallIndependentDifference

/-! # Either orientation gives the same independent-difference law -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateDifferenceLaw_eq_left_sub {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] :
    coordinateDifferenceLaw μ = (μ.prod μ).map (fun p : Coordinates d × Coordinates d => p.1-p.2) := by
  unfold coordinateDifferenceLaw
  calc
    _ = Measure.map (fun p : Coordinates d × Coordinates d => p.2-p.1)
        ((μ.prod μ).map Prod.swap) := by rw [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq]
    _ = _ := by rw [Measure.map_map (by fun_prop) measurable_swap]; rfl

end EllipticLaw
