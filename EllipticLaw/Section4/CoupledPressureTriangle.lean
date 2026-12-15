module

public import EllipticLaw.Section4.LocalLogPressureError
public import EllipticLaw.Section4.UniformPolynomialApproximation

/-! # A pointwise pressure comparison transported by the actual entry coupling -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem coupled_log_pressure_triangle {L M : EntryLaw}
    (C : EntryCoupling L.toCenteredUnitLaw M.toCenteredUnitLaw) {n : ℕ} (hn : 0 < n)
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ) {δ : ℝ}
    (hDiff : Integrable (fun x => |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
        Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n|) (coupledRowsMeasure C n (Fin n)) ∧
      (∫ x, |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
        Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n| ∂coupledRowsMeasure C n (Fin n)) ≤ δ) :
    (∫ x, phaseLogPressureError w S a (x, z) ∂sampleMeasure L.toCenteredUnitLaw (Fin n)) ≤
      δ + ∫ x, phaseLogPressureError w S a (x, z) ∂sampleMeasure M.toCenteredUnitLaw (Fin n) := by
  let μ := coupledRowsMeasure C n (Fin n)
  let H := fun x : SampleSpace (Fin n) => phaseLogPressureError w S a (x, z)
  have hH : Measurable H := (phaseLogPressureError_measurable w S a).comp
    (measurable_id.prodMk measurable_const)
  have hiLeft : Integrable (fun x => H (coupledRowsLeft x)) μ :=
    ((coupledRowsLeft_measurePreserving C).integrable_comp hH.aestronglyMeasurable).mpr
      (phaseLogPressureError_fiber_integrable L w S a z)
  have hiRight : Integrable (fun x => H (coupledRowsRight x)) μ :=
    ((coupledRowsRight_measurePreserving C).integrable_comp hH.aestronglyMeasurable).mpr
      (phaseLogPressureError_fiber_integrable M w S a z)
  let d := fun x => |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
    Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n|
  have hPoint (x : Fin n → Fin n → ℂ × ℂ) : H (coupledRowsLeft x) ≤ d x + H (coupledRowsRight x) := by
    have hh := abs_sub_le
      (Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n)
      (Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n)
      (permanentPressure S a z)
    rw [abs_sub_comm (Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n)
      (Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n)] at hh
    simpa only [H, d, phaseLogPressureError, normalizedPhaseLog, randomPolynomialValue, Fintype.card_fin] using! hh
  have hh := integral_mono hiLeft (hDiff.1.add hiRight) hPoint
  simp only [Pi.add_apply] at hh
  rw [integral_add hDiff.1 hiRight] at hh
  have hL := integral_comp_measurePreserving (coupledRowsLeft_measurePreserving C) hH.aestronglyMeasurable
  have hR := integral_comp_measurePreserving (coupledRowsRight_measurePreserving C) hH.aestronglyMeasurable
  change (∫ x, H (coupledRowsLeft x) ∂μ) = ∫ x, H x ∂sampleMeasure L.toCenteredUnitLaw (Fin n) at hL
  change (∫ x, H (coupledRowsRight x) ∂μ) = ∫ x, H x ∂sampleMeasure M.toCenteredUnitLaw (Fin n) at hR
  rw [hL, hR] at hh
  exact hh.trans (add_le_add hDiff.2 (le_refl _))

end EllipticLaw.Section4
