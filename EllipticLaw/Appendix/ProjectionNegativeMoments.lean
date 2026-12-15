module

public import EllipticLaw.Appendix.NegativePowerJensen
public import EllipticLaw.Appendix.CoordinateProjectionSmallBall

/-! # Appendix A.3: uniform negative moments of unit support projections -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem projection_negativeMoment_bounds {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] {C a b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hba : b < a)
    (hSB : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun i => x i)) C a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂μ, coordinateLinearForm l (fun i => x i) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun i => x i)‖ ^ (-b)) μ ∧
      (∫ x, ‖coordinateLinearForm l (fun i => x i)‖ ^ (-b) ∂μ) ≤ K := by
  have hJ : 0 ≤ ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-a / b) := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact Real.rpow_nonneg (by linarith) _
  refine ⟨1 + C * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-a / b), by nlinarith, ?_⟩
  intro l hl
  have h := hSB l hl
  refine ⟨h.ae_ne_zero (by linarith), ?_⟩
  exact h.negativeMoment_integrable_bound (by unfold coordinateLinearForm; fun_prop) hC hb hba

theorem PairLaw.projection_negativeThirdMoment (P : PairLaw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ l : Fin P.dim → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂P.law, coordinateLinearForm l (fun i => x i) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun i => x i)‖ ^ (-(1 / 3 : ℝ))) P.law ∧
      (∫ x, ‖coordinateLinearForm l (fun i => x i)‖ ^ (-(1 / 3 : ℝ)) ∂P.law) ≤ K := by
  obtain ⟨C, hC, h⟩ := P.linearProjection_smallBall
  apply projection_negativeMoment_bounds P.law hC.le (by norm_num) (by norm_num : (1 / 3 : ℝ) < 2 / 5)
  intro l hl
  simpa only [sub_zero] using h l hl 0

theorem DiagonalLaw.projection_negativeThirdMoment (D : DiagonalLaw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ l : Fin D.dim → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂D.law, coordinateLinearForm l (fun i => x i) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun i => x i)‖ ^ (-(1 / 3 : ℝ))) D.law ∧
      (∫ x, ‖coordinateLinearForm l (fun i => x i)‖ ^ (-(1 / 3 : ℝ)) ∂D.law) ≤ K := by
  obtain ⟨C, hC, h⟩ := D.linearProjection_smallBall
  apply projection_negativeMoment_bounds D.law hC.le (by norm_num) (by norm_num : (1 / 3 : ℝ) < 2 / 5)
  intro l hl
  simpa only [sub_zero] using h l hl 0

end EllipticLaw
