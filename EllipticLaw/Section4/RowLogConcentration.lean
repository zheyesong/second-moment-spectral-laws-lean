module

public import EllipticLaw.Section4.RowLogResampling
public import EllipticLaw.Section4.FrozenAffineRows
public import EllipticLaw.Appendix.FiniteProductResamplingConcentration

/-! # Bernstein concentration and fourth moments for row-affine logarithms -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem row_affine_log_concentration (L : CenteredUnitLaw) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ w : ℂ, HasPowerSmallBall L.law (fun z => z - w) B β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι]
      (F : (Fin n → ι → ℂ) → ℂ), Measurable F → IsAffineInRows F →
      let μ := Measure.pi (fun _ : Fin n => rowMeasure L ι)
      let Y := fun x => Real.log ‖F x‖
      (∀ s : ℝ, 0 ≤ s → μ.real {x | s ≤ |Y x - ∫ y, Y y ∂μ|} ≤
        2 * Real.exp (-c * min (s ^ 2 / n) s)) ∧
      Integrable (fun x => (Y x - ∫ y, Y y ∂μ) ^ 4) μ ∧
      (∫ x, (Y x - ∫ y, Y y ∂μ) ^ 4 ∂μ) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨q, K, hq, hK, hrow⟩ := row_affine_log_resampling_power L hB hβ hEntry
  obtain ⟨c, C, hc, hC, hcon⟩ := finite_product_concentration_of_resampling q K hq hK
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn ι _ F hF hAffine μ Y
  apply hcon n hn (fun _ => ι → ℂ) (fun _ => rowMeasure L ι) Y hF.norm.log
  · intro k x
    exact row_affine_fixedPrefix_log_integrable (L.withPowerSmallBall hB hβ hEntry) hF hAffine k x
  · intro i x
    obtain ⟨a, b, hb⟩ := hAffine i x
    change ∀ y, F (Function.update x i y) = a + rowLinearForm b y at hb
    have he : (fun p : (ι → ℂ) × (ι → ℂ) => Real.exp (q *
        |Y (Function.update x i p.1) - Y (Function.update x i p.2)|)) =
        (fun p => Real.exp (q * |Real.log ‖rowAffineForm b a p.1‖ - Real.log ‖rowAffineForm b a p.2‖|)) := by
      funext p
      change Real.exp (q * |Real.log ‖F (Function.update x i p.1)‖ - Real.log ‖F (Function.update x i p.2)‖|) = _
      rw [hb, hb]
      rfl
    rw [he]
    exact hrow b a

end EllipticLaw.Section4
