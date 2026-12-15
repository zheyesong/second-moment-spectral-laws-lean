module

public import EllipticLaw.Section4.ApproximationLogEnvelope
public import EllipticLaw.Section4.PhaseRowReplacement

/-! # Uniform logarithmic approximation for the Section 4 phase polynomials -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem EntryLaw.uniform_randomPolynomial_log_approximation (L : EntryLaw) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ {n : ℕ} (hn : 0 < n) (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ),
        let C := boundedEntryApproximationCoupling L.toCenteredUnitLaw m
        Integrable (fun x => |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
          Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n|) (coupledRowsMeasure C n (Fin n)) ∧
          (∫ x, |Real.log ‖randomPolynomialValue w S a z (coupledRowsRight x)‖ / n -
            Real.log ‖randomPolynomialValue w S a z (coupledRowsLeft x)‖ / n| ∂(coupledRowsMeasure C n (Fin n))) ≤ ε := by
  intro ε hε
  obtain ⟨r₀, hr₀, _, hQL, hQM⟩ := L.exists_approximation_nonconcentration_scale
  have hsmall := (approximationLogEnvelope_tendsto_zero L r₀).eventually
    (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))
  obtain ⟨k, hk⟩ := hsmall.exists
  have herror := (boundedEntryApproximation_meanSquare_tendsto_zero L.toCenteredUnitLaw).sqrt.div_const (entryReplacementCutoff k)
  simp only [Real.sqrt_zero, zero_div] at herror
  have hE := herror.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))
  filter_upwards [hQM, L.approximation_diniEnvelope_bound, hE] with m hm hD he
  intro n hn w S a z
  let C := boundedEntryApproximationCoupling L.toCenteredUnitLaw m
  have hh := randomPolynomialValue_log_replacement C L.dini (boundedEntryApproximation_dini L.toCenteredUnitLaw m)
    hr₀ hQL hm hn w S a z (entryReplacementCutoff_pos k) (entryReplacementCutoff_le_one k)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hb := approximation_replacementBound_le_envelope L r₀ m k hD
  exact hb.trans (by linarith)

end EllipticLaw.Section4
