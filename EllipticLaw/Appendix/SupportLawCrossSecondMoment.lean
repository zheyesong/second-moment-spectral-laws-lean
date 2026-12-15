module

public import EllipticLaw.Appendix.SupportLawEnvelope
public import EllipticLaw.Appendix.RealStarCrossSecondMoment

/-! # One cross-part variance bound for all centered laws on the fixed supports -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem supportLaw_realStar_cross_secondMoment_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (L : StarSupportLaw P D),
      Integrable (fun x => c.crossEval x^2) (Measure.pi L.blockMeasure) ∧
      (∫ x, c.crossEval x^2 ∂(Measure.pi L.blockMeasure)) ≤ V*c.crossEnergy := by
  have hP := P.coordinateControl_nonneg
  refine ⟨(2*P.coordinateControl+1)^2,sq_pos_of_pos (by positivity),?_⟩
  intro ι _ _ c L
  apply c.crossEval_secondMoment_upper L (by positivity : 0 ≤ 2*P.coordinateControl+1)
  exact L.pair_norm_square_bound.trans (by linarith)

end EllipticLaw
