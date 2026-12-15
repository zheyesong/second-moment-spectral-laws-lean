module

public import EllipticLaw.Section4.RowLogConcentration
public import EllipticLaw.Section4.PhaseRowAffine
public import EllipticLaw.Appendix.NormalizedDeterminantFourthMoment

/-! # Concentration for the actual arbitrary-phase polynomial -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem randomPolynomialValue_log_integrable (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ) :
    Integrable (fun x => Real.log ‖randomPolynomialValue w S a z x‖)
      (sampleMeasure L.toCenteredUnitLaw (Fin n)) :=
  row_affine_log_integrable L (randomPolynomialValue_continuous w S a z).measurable
    (randomPolynomialValue_isAffineInRows w S a z)

theorem randomPolynomialValue_log_concentration (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ),
      let μ := sampleMeasure L (Fin n)
      let Y := fun x => Real.log ‖randomPolynomialValue w S a z x‖
      (∀ s : ℝ, 0 ≤ s → μ.real {x | s ≤ |Y x - ∫ y, Y y ∂μ|} ≤
        2 * Real.exp (-c * min (s ^ 2 / n) s)) ∧
      Integrable (fun x => (Y x / n - ∫ y, Y y / n ∂μ) ^ 4) μ ∧
      (∫ x, (Y x / n - ∫ y, Y y / n ∂μ) ^ 4 ∂μ) ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, hrow⟩ := row_affine_log_concentration L hB hβ hEntry
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn w S a z μ Y
  have hh := hrow hn (randomPolynomialValue w S a z)
    (randomPolynomialValue_continuous w S a z).measurable
    (randomPolynomialValue_isAffineInRows w S a z)
  exact ⟨hh.1, centered_fourth_moment_normalization μ Y (by exact_mod_cast hn) hh.2.1 hh.2.2⟩

end EllipticLaw.Section4
