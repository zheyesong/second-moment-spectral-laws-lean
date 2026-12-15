module

public import EllipticLaw.Appendix.SupportLawEnvelope
public import EllipticLaw.Appendix.UniformProjectedPairBounds
public import EllipticLaw.Appendix.UniformProjectedDiagonalBounds

/-! # Common density and mixed-moment bounds on the fixed supports -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem supportLaw_projectedDiagonal_uniform_of_density (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
      (∀ L : StarSupportLaw P D, L.diagonalMeasure ≤ (B:ℝ≥0∞) • volume →
        ∀ l : Fin D.dim → ℝ,
        Integrable (fun x => realCoordinateProjection l x^2) L.diagonalMeasure ∧
        (∫ x, realCoordinateProjection l x^2 ∂L.diagonalMeasure) ≤ V*realRowEnergy l) ∧
      (∀ L : StarSupportLaw P D, L.diagonalMeasure ≤ (B:ℝ≥0∞) • volume →
        ∀ l : Fin D.dim → ℝ, 0 < realRowEnergy l → ∀ w : ℂ,
        HasPowerSmallBall L.diagonalMeasure
          (fun x => (realCoordinateProjection l x:ℂ)/(Real.sqrt (realRowEnergy l):ℂ)-w) C (1/6)) := by
  let T := D.coordinateControl
  have hT : 0 ≤ T := D.coordinateControl_nonneg
  let C := 32*(B:ℝ)+T+1
  refine ⟨C,T+1,by dsimp only [C]; positivity,by positivity,?_,?_⟩
  · intro L hL l
    have hEl := realRowEnergy_nonneg l
    have hI := memLp_norm_square_integrable L.diagonalCoordinates_memLp
    have hpoint := realCoordinateProjection_square_bound l
    have hq : Measurable (realCoordinateProjection l) := by unfold realCoordinateProjection; fun_prop
    have hi : Integrable (fun x => realCoordinateProjection l x^2) L.diagonalMeasure := by
      apply (hI.const_mul (realRowEnergy l)).mono' (hq.pow_const 2).aestronglyMeasurable
      exact ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpoint x)
    refine ⟨hi,?_⟩
    have hh := integral_mono hi (hI.const_mul _) hpoint
    rw [integral_const_mul] at hh
    have hb := mul_le_mul_of_nonneg_left L.diagonal_norm_square_bound hEl
    dsimp only [T] at *
    nlinarith
  · intro L hL l hE w
    let a : Fin D.dim → ℂ := fun i => (l i:ℂ)
    have hea : coefficientEnergy a = realRowEnergy l := (realRowEnergy_eq_complex l).symm
    have hn : coefficientEnergy (normalizedLinearCoefficients a)=1 :=
      normalizedLinearCoefficients_energy a (by rw [hea]; exact hE)
    have hh := coordinate_projection_powerSmallBall D.dim_pos
      (D.dim_le_two.trans (by norm_num)) L.diagonalMeasure hL L.diagonalCoordinates_memLp
      (normalizedLinearCoefficients a) hn w
    have hf : (fun x : Coordinates D.dim => coordinateLinearForm (normalizedLinearCoefficients a) (fun j => x j)-w) =
        (fun x => (realCoordinateProjection l x:ℂ)/(Real.sqrt (realRowEnergy l):ℂ)-w) := by
      funext x
      rw [normalizedLinearCoefficients_form,hea,← realCoordinateProjection_complex]
    rw [hf] at hh
    exact (hh.mono_constant (by dsimp only [C,T]; linarith [L.diagonal_norm_square_bound])).mono_power
      (by dsimp only [C]; positivity) (by norm_num)

end EllipticLaw
