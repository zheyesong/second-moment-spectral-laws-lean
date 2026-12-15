module

public import EllipticLaw.Appendix.LogPressureComparison
public import EllipticLaw.Appendix.DeterminantLogIntegrability

/-! # The comparison (3.10) for the actual reciprocal random matrix -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem reciprocalMatrix_continuous (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    Continuous (reciprocalMatrix P D S) := by
  have hU := P.U.continuous_of_finiteDimensional
  have hV := P.V.continuous_of_finiteDimensional
  have hD := D.label.continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold reciprocalMatrix
  split_ifs <;> fun_prop

theorem reciprocalDeterminant_continuous (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) :
    Continuous (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z) :=
  (continuous_const.sub (reciprocalMatrix_continuous P D S)).matrix_det

theorem determinant_pressure_comparison_of_concentration (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : PairLaw) (D : DiagonalLaw) (n : ℕ), 0 < n →
      ∀ (S : Profile (Fin n)), (∀ i j, S i j = S j i) → ∀ z : ℂ,
      (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z) ≠ 0 →
      Integrable (fun ω => ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖ ^ 4)
        (sampleMeasure P D n) →
      (∀ s : ℝ, 0 ≤ s → (sampleMeasure P D n).real {ω | s ≤
        Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖ -
          ∫ x, Real.log ‖characteristicDeterminant (reciprocalMatrix P D S x) z‖ ∂sampleMeasure P D n} ≤
        2 * Real.exp (-c * min (s ^ 2 / n) s)) →
      Integrable (fun ω =>
        (Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖ -
          ∫ x, Real.log ‖characteristicDeterminant (reciprocalMatrix P D S x) z‖ ∂sampleMeasure P D n) ^ 4)
        (sampleMeasure P D n) →
      (∫ ω, (Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖ -
          ∫ x, Real.log ‖characteristicDeterminant (reciprocalMatrix P D S x) z‖ ∂sampleMeasure P D n) ^ 4
        ∂sampleMeasure P D n) ≤ C * (n : ℝ) ^ 2 →
      let M := secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
      let F := fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
      let r := momentRatio n M F
      (∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - pressure n M| ∂sampleMeasure P D n) ≤
        K * (Real.sqrt r + r + Real.sqrt (1 / (n : ℝ))) := by
  obtain ⟨K, hK, hb⟩ := log_pressure_comparison_of_concentration c C hc hC
  refine ⟨K, hK, ?_⟩
  intro P D n hn S hsym z hne hi4 htail hiCenter4 hCenter4 M F r
  have hlog := determinant_log_integrability_of_nonzero P D S hsym z hne
  have hh := hb (SampleSpace P D n) (sampleMeasure P D n)
    (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z)
    (reciprocalDeterminant_continuous P D S z).measurable hlog.1 hlog.2
    (determinant_square_integrable P D S hsym z) hi4 n hn htail hiCenter4 hCenter4
  simpa only [normalizedLogDet, Fintype.card_fin] using! hh

end EllipticLaw
