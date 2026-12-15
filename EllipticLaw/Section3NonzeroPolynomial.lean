module

public import EllipticLaw.StarConcentrationConsequences

/-! # Proposition 3.5 at every nonzero determinant polynomial

Nonzero spectral shifts are a convenient sufficient condition. The statement
below uses exactly the nonzero-polynomial assumption in the paper, so it also
applies at zero whenever the determinant is nontrivial on the support.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem determinant_pressure_comparison_of_nonzero (P : PairLaw) (D : DiagonalLaw) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)),
      (∀ i j, S i j = S j i) → ∀ (z : ℂ),
      (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z) ≠ 0 →
      Integrable (fun ω => ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖^4)
        (sampleMeasure P D n) →
      let M := secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
      let F := fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
      let r := momentRatio n M F
      (∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - pressure n M|
        ∂sampleMeasure P D n) ≤ K*(Real.sqrt r+r+Real.sqrt (1/(n:ℝ))) := by
  obtain ⟨c,C,hc,hC,hconc⟩ := determinant_concentration P D
  obtain ⟨K,hK,hb⟩ := determinant_pressure_comparison_of_concentration c C hc hC
  refine ⟨K,hK,?_⟩
  intro n hn S hsym z hne hi4 M F r
  have hh := hconc n hn S hsym z
  apply hb P D n hn S hsym z hne hi4 ?_ hh.2.1 hh.2.2
  intro s hs
  let Y : SampleSpace P D n → ℝ := fun ω =>
    Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖
  have hsub : {ω | s ≤ Y ω-∫ x, Y x ∂sampleMeasure P D n} ⊆
      {ω | s ≤ |Y ω-∫ x, Y x ∂sampleMeasure P D n|} := by
    intro ω hω
    change s ≤ Y ω-∫ x, Y x ∂sampleMeasure P D n at hω
    change s ≤ |Y ω-∫ x, Y x ∂sampleMeasure P D n|
    exact hω.trans (le_abs_self _)
  exact (measureReal_mono hsub (by finiteness)).trans (hh.1 s hs)

end EllipticLaw
