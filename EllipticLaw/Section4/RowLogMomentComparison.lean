module

public import EllipticLaw.Section4.RowLogConcentration
public import EllipticLaw.Appendix.LogPressureComparison

/-! # The logarithmic comparison from resampling and a relative fourth moment -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem row_affine_log_moment_comparison (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι]
      (F : (Fin n → ι → ℂ) → ℂ), Measurable F → IsAffineInRows F →
      let μ := Measure.pi (fun _ : Fin n => rowMeasure L ι)
      (∀ᵐ x ∂μ, F x ≠ 0) → Integrable (fun x => ‖F x‖ ^ 2) μ →
      Integrable (fun x => ‖F x‖ ^ 4) μ →
      let M := ∫ x, ‖F x‖ ^ 2 ∂μ
      let V := ∫ x, ‖F x‖ ^ 4 ∂μ
      let r := momentRatio n M V
      (∫ x, |Real.log ‖F x‖ / n - pressure n M| ∂μ) ≤
        K * (Real.sqrt r + r + Real.sqrt (1 / (n : ℝ))) := by
  obtain ⟨c, C, hc, hC, hb⟩ := row_affine_log_concentration L hB hβ hEntry
  obtain ⟨K, hK, hcomp⟩ := log_pressure_comparison_of_concentration c C hc hC
  refine ⟨K, hK, ?_⟩
  intro n hn ι _ F hF hAffine μ hne hi2 hi4 M V r
  have hh := hb hn F hF hAffine
  apply hcomp (Fin n → ι → ℂ) μ F hF hne
    (row_affine_log_integrable (L.withPowerSmallBall hB hβ hEntry) hF hAffine) hi2 hi4 n hn
    ?_ hh.2.1 hh.2.2
  intro s hs
  have hsub : {x | s ≤ Real.log ‖F x‖ - ∫ y, Real.log ‖F y‖ ∂μ} ⊆
      {x | s ≤ |Real.log ‖F x‖ - ∫ y, Real.log ‖F y‖ ∂μ|} := by
    intro x hx
    change s ≤ Real.log ‖F x‖ - ∫ y, Real.log ‖F y‖ ∂μ at hx
    change s ≤ |Real.log ‖F x‖ - ∫ y, Real.log ‖F y‖ ∂μ|
    exact hx.trans (le_abs_self _)
  exact (measureReal_mono hsub).trans (hh.1 s hs)

end EllipticLaw.Section4
