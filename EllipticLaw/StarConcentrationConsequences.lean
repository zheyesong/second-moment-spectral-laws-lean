module

public import EllipticLaw.Appendix.StarSmallBallTheorem
public import EllipticLaw.Appendix.DeterminantConcentration
public import EllipticLaw.Appendix.DeterminantJensenFromSmallBall
public import EllipticLaw.Appendix.AlmostSureDeterminantConcentration
public import EllipticLaw.Appendix.LocalDeterminantConcentration

/-! # Unconditional Section 3 concentration and Jensen comparison from the proved star theorem -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem determinant_concentration (P : PairLaw) (D : DiagonalLaw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (S : Profile (Fin n)), (∀ i j, S i j = S j i) → ∀ z : ℂ,
      let Y := fun ω => Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖
      (∀ s : ℝ, 0 ≤ s → (sampleMeasure P D n).real {ω | s ≤ |Y ω - ∫ x, Y x ∂sampleMeasure P D n|} ≤
        2 * Real.exp (-c * min (s ^ 2 / n) s)) ∧
      Integrable (fun ω => (Y ω - ∫ x, Y x ∂sampleMeasure P D n) ^ 4) (sampleMeasure P D n) ∧
      (∫ ω, (Y ω - ∫ x, Y x ∂sampleMeasure P D n) ^ 4 ∂sampleMeasure P D n) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact determinant_concentration_of_star_smallBall P D A hA hSf

theorem determinant_pressure_comparison (P : PairLaw) (D : DiagonalLaw) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)),
      (∀ i j, S i j = S j i) → ∀ (z : ℂ), z ≠ 0 →
      Integrable (fun ω => ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖ ^ 4)
        (sampleMeasure P D n) →
      let M := secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
      let F := fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z
      let r := momentRatio n M F
      (∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - pressure n M| ∂sampleMeasure P D n) ≤
        K * (Real.sqrt r + r + Real.sqrt (1 / (n : ℝ))) := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact determinant_pressure_comparison_of_star_smallBall P D A hA hSf

theorem ae_determinant_fluctuation_zero (P : PairLaw) (D : DiagonalLaw)
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1))) (z : ℂ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => normalizedLogDet (X n ω) z -
      ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1))
        atTop (nhds 0) := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact ae_determinant_fluctuation_zero_of_star_smallBall P D A hA hSf S hsym μ X hX hlaw z

theorem ae_local_L1_determinant_concentration (P : PairLaw) (D : DiagonalLaw)
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1)))
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∀ᵐ w ∂μ, Tendsto (fun n => ∫ z,
      |normalizedLogDet (X n w) z -
        ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1)| ∂ν)
          atTop (nhds 0) := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact ae_local_L1_determinant_concentration_of_star_smallBall P D A hA hSf S hsym μ X hX hlaw ν

theorem ae_integer_disk_determinant_concentration (P : PairLaw) (D : DiagonalLaw)
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1))) :
    ∀ᵐ w ∂μ, ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |normalizedLogDet (X n w) z -
        ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1)|)
          atTop (nhds 0) := by
  obtain ⟨A,hA,hSf,hSg⟩ := original_and_bounded_star_smallBall P D
  exact ae_integer_disk_determinant_concentration_of_star_smallBall P D A hA hSf S hsym μ X hX hlaw

end EllipticLaw
