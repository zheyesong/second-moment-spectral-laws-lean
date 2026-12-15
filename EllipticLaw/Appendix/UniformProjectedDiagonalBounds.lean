module

public import EllipticLaw.Appendix.UniformApproximationCoordinateBounds
public import EllipticLaw.Appendix.BilinearSmallBallFromProjections

/-! # Uniform normalized real diagonal projections for all approximation stages -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realCoordinateProjection_zero_of_energy_zero {d : ℕ} (l : Fin d → ℝ)
    (h : realRowEnergy l = 0) (x : Coordinates d) : realCoordinateProjection l x = 0 := by
  have hh := realCoordinateProjection_square_bound l x
  rw [h,zero_mul] at hh
  nlinarith

theorem DiagonalLaw.coordinateLawFamily_projectedLocal_uniform (D : DiagonalLaw) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
      (∀ (m : Option ℕ) (l : Fin D.dim → ℝ),
        Integrable (fun x => realCoordinateProjection l x^2) (D.coordinateLawFamily m) ∧
        (∫ x, realCoordinateProjection l x^2 ∂(D.coordinateLawFamily m)) ≤ V*realRowEnergy l) ∧
      (∀ (m : Option ℕ) (l : Fin D.dim → ℝ), 0 < realRowEnergy l →
        ∀ w : ℂ, HasPowerSmallBall (D.coordinateLawFamily m)
          (fun x => (realCoordinateProjection l x:ℂ)/(Real.sqrt (realRowEnergy l):ℂ)-w) C (1/6)) := by
  obtain ⟨D0,M,hM,hDensity,hMoment⟩ := D.coordinateLawFamily_uniform_bounds
  let C := 32*(D0:ℝ)+M+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,M+1,hC,by positivity,?_,?_⟩
  · intro m l
    have hEl := realRowEnergy_nonneg l
    have hI := memLp_norm_square_integrable (D.coordinateLawFamily_memLp m)
    have hpoint : ∀ x, realCoordinateProjection l x^2 ≤ realRowEnergy l*‖x‖^2 :=
      realCoordinateProjection_square_bound l
    have hq : Measurable (realCoordinateProjection l) := by unfold realCoordinateProjection; fun_prop
    have hi : Integrable (fun x => realCoordinateProjection l x^2) (D.coordinateLawFamily m) := by
      apply (hI.const_mul (realRowEnergy l)).mono' (hq.pow_const 2).aestronglyMeasurable
      filter_upwards [] with x
      change ‖realCoordinateProjection l x^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint x
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫ x, realRowEnergy l*‖x‖^2 ∂(D.coordinateLawFamily m) := integral_mono hi (hI.const_mul _) hpoint
      _ = realRowEnergy l*(∫ x, ‖x‖^2 ∂(D.coordinateLawFamily m)) := integral_const_mul _ _
      _ ≤ realRowEnergy l*M := mul_le_mul_of_nonneg_left (hMoment m) hEl
      _ ≤ _ := by nlinarith
  · intro m l hE w
    let a : Fin D.dim → ℂ := fun i => (l i:ℂ)
    have hea : coefficientEnergy a = realRowEnergy l := (realRowEnergy_eq_complex l).symm
    have hn : coefficientEnergy (normalizedLinearCoefficients a) = 1 :=
      normalizedLinearCoefficients_energy a (by rw [hea]; exact hE)
    have hh := coordinate_projection_powerSmallBall D.dim_pos (by have h := D.dim_le_two; omega : D.dim ≤ 4)
      (D.coordinateLawFamily m) (hDensity m) (D.coordinateLawFamily_memLp m)
      (normalizedLinearCoefficients a) hn w
    have hf : (fun x : Coordinates D.dim => coordinateLinearForm (normalizedLinearCoefficients a) (fun j => x j)-w) =
        (fun x => (realCoordinateProjection l x:ℂ)/(Real.sqrt (realRowEnergy l):ℂ)-w) := by
      funext x
      rw [normalizedLinearCoefficients_form,hea,← realCoordinateProjection_complex]
    rw [hf] at hh
    have hbound : 32*(D0:ℝ)+(∫ x : Coordinates D.dim, ‖x‖^2 ∂(D.coordinateLawFamily m)) ≤ C := by
      dsimp [C]
      linarith [hMoment m]
    exact (hh.mono_constant hbound).mono_power hC.le (by norm_num)

end EllipticLaw
