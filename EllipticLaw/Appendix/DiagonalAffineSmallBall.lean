module

public import EllipticLaw.Appendix.DiagonalCoefficientLp
public import EllipticLaw.Appendix.NormalizedMatrixRows
public import EllipticLaw.Appendix.SmallBallScaleTransfer

/-! # A full coefficient-scale small-ball estimate for one affine diagonal block -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem DiagonalLaw.affineBlock_fullScale_smallBall (D : DiagonalLaw) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : ℂ) (l : Fin D.dim → ℂ),
      let M := Real.sqrt (‖c‖ ^ 2 + coefficientEnergy l)
      0 < M → HasPowerSmallBall D.law
        (fun x => (c + diagonalLocalFunction D l x) / (M : ℂ)) A (1 / 5) := by
  obtain ⟨C, hC, hsmall⟩ := D.linearProjection_smallBall
  obtain ⟨V, hV, hvar⟩ := D.coefficient_secondMoment_bounds
  refine ⟨C + 4 * V + 4, by positivity, ?_⟩
  intro c l M hM
  let B := Real.sqrt (coefficientEnergy l)
  have hBsq : B ^ 2 = coefficientEnergy l := Real.sq_sqrt (coefficientEnergy_nonneg l)
  have hMscale : M ^ 2 = ‖c‖ ^ 2 + B ^ 2 := by
    dsimp only [M]
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (coefficientEnergy_nonneg l)), hBsq]
  have hSB : 0 < B → ∀ w : ℂ, HasPowerSmallBall D.law
      (fun x => ((c + diagonalLocalFunction D l x) - w) / (B : ℂ)) C (2 / 5) := by
    intro hBp w
    have hE : 0 < coefficientEnergy l := by rw [← hBsq]; positivity
    have hh := hsmall (normalizedLinearCoefficients l) (normalizedLinearCoefficients_energy l hE)
      ((w - c) / (B : ℂ))
    have hfun : (fun x : Coordinates D.dim =>
        coordinateLinearForm (normalizedLinearCoefficients l) (fun i => x i) - (w - c) / (B : ℂ)) =
        (fun x => (c + diagonalLocalFunction D l x - w) / (B : ℂ)) := by
      funext x
      rw [normalizedLinearCoefficients_form]
      dsimp only [diagonalLocalFunction, B]
      ring
    rwa [hfun] at hh
  have hi : Integrable (fun x => ‖(c + diagonalLocalFunction D l x) - c‖ ^ 2) D.law := by
    simpa only [add_sub_cancel_left] using!
      memLp_norm_square_integrable (diagonalLocalFunction_memLp D l)
  have hv : (∫ x, ‖(c + diagonalLocalFunction D l x) - c‖ ^ 2 ∂D.law) ≤ V * B ^ 2 := by
    simpa only [add_sub_cancel_left, hBsq] using! (hvar l).2
  have hh := smallBall_nonconstant_to_full_scale D.law (fun x => c + diagonalLocalFunction D l x) c
    (Real.sqrt_nonneg _) hM hC.le hV.le (by norm_num : (0 : ℝ) < 2 / 5)
    (by norm_num : (2 / 5 : ℝ) ≤ 2) hMscale hi hv hSB
  simpa only [show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num] using hh

end EllipticLaw
