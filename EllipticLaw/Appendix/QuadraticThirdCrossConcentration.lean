module

public import EllipticLaw.Appendix.QuadraticCrossConcentration

/-! # Four-corner decoupling with the paper's inverse third moment -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem quadratic_cross_third_fourth_probability {C : ℝ} (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {d e : ℕ}
      (μ : Measure (Coordinates d)) (ν : Measure (Coordinates e))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ l : Fin d → ℂ, coefficientEnergy l = 1 → ∀ w : ℂ,
        HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)-w) C (3/8)) →
      (∀ l : Fin e → ℂ, coefficientEnergy l = 1 → ∀ w : ℂ,
        HasPowerSmallBall ν (fun x => coordinateLinearForm l (fun j => x j)-w) C (3/8)) →
      ∀ (K : Fin d → Fin e → ℂ), 0 < matrixRowEnergy K →
      ∀ (a : Coordinates d → ℂ) (b : Coordinates e → ℂ), Measurable a → Measurable b →
      ∀ (w : ℂ) (s : ℝ), 0 < s →
        ((μ.prod ν).real {p | ‖a p.1+b p.2+coordinateBilinearForm K p.1 p.2-w‖ ≤ s})^4 ≤
          C*L*(4*s)^(1/3:ℝ)*matrixRowEnergy K^(-(1/6:ℝ)) := by
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨L,hL,hNeg⟩ := uniform_matrix_negativeMoment (α := 3/8) hC0
    (by norm_num : (0:ℝ) < 1/3) (by norm_num : (1/3:ℝ) < 3/8)
  refine ⟨L,hL,?_⟩
  intro d e μ ν _ _ hμ hν K hK a b ha hb w s hs
  have hνdiff : ∀ l : Fin e → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall (coordinateDifferenceLaw ν) (fun x => coordinateLinearForm l (fun j => x j)) C (3/8) := by
    intro l hl
    simpa only [sub_zero] using coordinateDifferenceLaw_projection_smallBall ν l (hν l hl) 0
  have hμdiff : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall (coordinateDifferenceLaw μ) (fun x => coordinateLinearForm l (fun j => x j)) C (1/3) := by
    intro l hl
    have hh := coordinateDifferenceLaw_projection_smallBall μ l (hμ l hl) 0
    simp only [sub_zero] at hh
    exact hh.mono_power hC0 (by norm_num)
  obtain ⟨hpos,hi,hbound⟩ := hNeg (coordinateDifferenceLaw ν) hνdiff K hK
  have hdec := bilinear_decoupling_probability μ ν K ha hb w s
  rw [decoupled_bilinear_probability_identity] at hdec
  have hbil := bilinear_probability_from_projection_negativeMoment
    (coordinateDifferenceLaw μ) (coordinateDifferenceLaw ν) hC (by norm_num)
    hμdiff K hpos hi (mul_pos (by norm_num : (0:ℝ) < 4) hs)
  have hmul := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ C*(4*s)^(1/3:ℝ) by positivity)
  exact hdec.trans (hbil.trans (hmul.trans_eq (by ring)))

end EllipticLaw
