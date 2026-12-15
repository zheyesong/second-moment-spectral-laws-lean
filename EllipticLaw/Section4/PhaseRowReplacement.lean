module

public import EllipticLaw.Section4.RowReplacementTheorem
public import EllipticLaw.Section4.PhaseRowAffine

/-! # Row replacement for the actual arbitrary-phase Section 4 polynomial -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem randomPolynomialValue_log_replacement {L M : CenteredUnitLaw}
    (C : EntryCoupling L M) (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
      Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n|) (coupledRowsMeasure C n (Fin n)) ∧
      (∫ x, |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
        Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n| ∂(coupledRowsMeasure C n (Fin n))) ≤
        C.replacementBound r₀ δ :=
  row_affine_normalized_log_transport hn C hDL hDM hr₀ hQL hQM
    (randomPolynomialValue_continuous w S a z).measurable (randomPolynomialValue_isAffineInRows w S a z) hδ hδ1

end EllipticLaw.Section4
