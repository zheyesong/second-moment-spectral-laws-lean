module

public import EllipticLaw.Section4.CoupledPressureTriangle

/-! # The expected local pressure error under logarithmic row replacement -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem local_log_pressure_error_transport {L M : EntryLaw}
    (C : EntryCoupling L.toCenteredUnitLaw M.toCenteredUnitLaw) {n : ℕ} (hn : 0 < n)
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ)
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] {δ : ℝ}
    (hDiff : ∀ z : ℂ, Integrable (fun x => |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
        Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n|) (coupledRowsMeasure C n (Fin n)) ∧
      (∫ x, |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
        Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n| ∂coupledRowsMeasure C n (Fin n)) ≤ δ)
    (hRight : Integrable (phaseLogPressureError w S a)
      ((sampleMeasure M.toCenteredUnitLaw (Fin n)).prod ((volume : Measure ℂ).restrict E))) :
    Integrable (phaseLogPressureError w S a)
      ((sampleMeasure L.toCenteredUnitLaw (Fin n)).prod ((volume : Measure ℂ).restrict E)) ∧
      localLogPressureError L.toCenteredUnitLaw w S a E ≤
        ((volume : Measure ℂ).restrict E).real Set.univ * δ + localLogPressureError M.toCenteredUnitLaw w S a E := by
  let ν := (volume : Measure ℂ).restrict E
  let μL := sampleMeasure L.toCenteredUnitLaw (Fin n)
  let μM := sampleMeasure M.toCenteredUnitLaw (Fin n)
  let B := fun z => δ + ∫ x, phaseLogPressureError w S a (x, z) ∂μM
  have hMean (z : ℂ) : (∫ x, phaseLogPressureError w S a (x, z) ∂μL) ≤ B z :=
    coupled_log_pressure_triangle C hn w S a z (hDiff z)
  have hiB : Integrable B ν := (integrable_const δ).add hRight.integral_prod_right
  have hj := integrable_nonnegative_prod_of_integrable_fiber_bound ν μL
    ((phaseLogPressureError_measurable w S a).comp measurable_swap)
    (fun p => abs_nonneg _) B hiB
    (ae_of_all ν (fun z => ⟨phaseLogPressureError_fiber_integrable L w S a z, hMean z⟩))
  have hLeft : Integrable (phaseLogPressureError w S a) (μL.prod ν) := by
    simpa only [Function.comp_def] using! hj.1.swap
  refine ⟨hLeft, ?_⟩
  have hLswap := integral_integral_swap (f := fun x z => phaseLogPressureError w S a (x, z)) hLeft
  have hRswap := integral_integral_swap (f := fun x z => phaseLogPressureError w S a (x, z)) hRight
  have hh := integral_mono_ae hLeft.integral_prod_right hiB (ae_of_all ν hMean)
  change (∫ z, (∫ x, phaseLogPressureError w S a (x, z) ∂μL) ∂ν) ≤
    ∫ z, (δ + ∫ x, phaseLogPressureError w S a (x, z) ∂μM) ∂ν at hh
  rw [integral_add (integrable_const _) hRight.integral_prod_right, integral_const] at hh
  change (∫ x, (∫ z, phaseLogPressureError w S a (x, z) ∂ν) ∂μL) ≤
    ν.real Set.univ * δ + ∫ x, (∫ z, phaseLogPressureError w S a (x, z) ∂ν) ∂μM
  rw [hLswap, hRswap]
  simpa only [smul_eq_mul] using! hh

end EllipticLaw.Section4
