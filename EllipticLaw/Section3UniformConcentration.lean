module

public import EllipticLaw.Appendix.EnvelopeStarResampling
public import EllipticLaw.Appendix.DeterminantConcentrationKernel

/-! # Proposition 3.5 with constants chosen before the law in a common envelope -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_envelope_determinant_concentration (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : StarSupportLaw P D) (hL : HasStarLawEnvelope L B M)
      (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1),
      let P0 := L.toPairLaw ⟨B,hL.1⟩ hK
      let D0 := L.toDiagonalLaw ⟨B,hL.2.1⟩
      ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)), (∀ i j, S i j=S j i) → ∀ z : ℂ,
        let Y := fun ω => Real.log ‖characteristicDeterminant (reciprocalMatrix P0 D0 S ω) z‖
        (∀ s : ℝ, 0 ≤ s → (sampleMeasure P0 D0 n).real
          {ω | s ≤ |Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n|} ≤ 2*Real.exp (-c*min (s^2/n) s)) ∧
        Integrable (fun ω => (Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n)^4) (sampleMeasure P0 D0 n) ∧
        (∫ ω, (Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n)^4 ∂sampleMeasure P0 D0 n) ≤ C*(n:ℝ)^2 := by
  obtain ⟨K,hK,hRes⟩ := uniform_envelope_ownedStar_log_resampling P D B hM
  obtain ⟨c,C,hc,hC,hCon⟩ := determinant_concentration_from_uniform_resampling (1/192) K (by norm_num) hK
  refine ⟨c,C,hc,hC,?_⟩
  intro L hL hKappa P0 D0
  exact hCon P0 D0 (hRes L hL hKappa)

theorem uniform_envelope_determinant_pressure_comparison (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : StarSupportLaw P D) (hL : HasStarLawEnvelope L B M)
      (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1),
      let P0 := L.toPairLaw ⟨B,hL.1⟩ hK
      let D0 := L.toDiagonalLaw ⟨B,hL.2.1⟩
      ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)), (∀ i j, S i j=S j i) → ∀ (z : ℂ),
        (fun ω => characteristicDeterminant (reciprocalMatrix P0 D0 S ω) z)≠0 →
        Integrable (fun ω => ‖characteristicDeterminant (reciprocalMatrix P0 D0 S ω) z‖^4)
          (sampleMeasure P0 D0 n) →
        let m := secondMoment (sampleMeasure P0 D0 n) (reciprocalMatrix P0 D0 S) z
        let f := fourthMoment (sampleMeasure P0 D0 n) (reciprocalMatrix P0 D0 S) z
        let r := momentRatio n m f
        (∫ ω, |normalizedLogDet (reciprocalMatrix P0 D0 S ω) z-pressure n m| ∂sampleMeasure P0 D0 n) ≤
          K*(Real.sqrt r+r+Real.sqrt (1/(n:ℝ))) := by
  obtain ⟨c,C,hc,hC,hCon⟩ := uniform_envelope_determinant_concentration P D B hM
  obtain ⟨K,hK,hb⟩ := determinant_pressure_comparison_of_concentration c C hc hC
  refine ⟨K,hK,?_⟩
  intro L hL hKappa P0 D0 n hn S hsym z hne hi4 m f r
  have hh := hCon L hL hKappa n hn S hsym z
  apply hb P0 D0 n hn S hsym z hne hi4 ?_ hh.2.1 hh.2.2
  intro s hs
  let Y : SampleSpace P0 D0 n → ℝ := fun ω =>
    Real.log ‖characteristicDeterminant (reciprocalMatrix P0 D0 S ω) z‖
  have hsub : {ω | s ≤ Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n} ⊆
      {ω | s ≤ |Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n|} := by
    intro ω hω
    change s ≤ Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n at hω
    change s ≤ |Y ω-∫ x, Y x ∂sampleMeasure P0 D0 n|
    exact hω.trans (le_abs_self _)
  exact (measureReal_mono hsub (by finiteness)).trans (hh.1 s hs)

end EllipticLaw
