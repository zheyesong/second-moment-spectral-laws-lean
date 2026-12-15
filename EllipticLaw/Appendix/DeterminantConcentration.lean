module

public import EllipticLaw.Appendix.OwnedStarPrefixIntegrability
public import EllipticLaw.Appendix.OwnedStarResampling
public import EllipticLaw.Appendix.FiniteProductResamplingConcentration
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # Proposition 3.5 concentration from the explicit full-star small-ball input

The independent-star regrouping, all frozen-prefix integrability, Doob
averaging, and transfer back to the actual sampling law are proved.
The only remaining probabilistic input here is the uniform A.3 full-star
small-ball estimate, which this theorem states explicitly as a hypothesis.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem determinant_concentration_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D a ω / (starPaperM P D a : ℂ)) A (1 / 48)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (S : Profile (Fin n)), (∀ i j, S i j = S j i) → ∀ z : ℂ,
      let Y := fun ω => Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖
      (∀ s : ℝ, 0 ≤ s → (sampleMeasure P D n).real {ω | s ≤ |Y ω - ∫ x, Y x ∂sampleMeasure P D n|} ≤
        2 * Real.exp (-c * min (s ^ 2 / n) s)) ∧
      Integrable (fun ω => (Y ω - ∫ x, Y x ∂sampleMeasure P D n) ^ 4) (sampleMeasure P D n) ∧
      (∫ ω, (Y ω - ∫ x, Y x ∂sampleMeasure P D n) ^ 4 ∂sampleMeasure P D n) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨K, hK, hres⟩ := ownedStar_log_resampling_of_smallBall P D A hA hSB
  obtain ⟨c, C, hc, hC, hb⟩ := finite_product_concentration_of_resampling (1 / 192) K
    (by norm_num) hK
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn S hsym z Y
  let F : IndependentStars P D n → ℝ := Y ∘ assembleOwnedStars P D
  have hY : Measurable Y := (reciprocalDeterminant_continuous P D S z).measurable.norm.log
  have hF : Measurable F := hY.comp (assembleOwnedStars_measurable P D n)
  have hFib (k : ℕ) (x : IndependentStars P D n) :
      Integrable (fun y => F (fixedPrefix k x y))
        (Measure.pi (fun _ : Fin n => starMeasure P D (Fin n))) := by
    exact ownedStar_prefix_log_integrable P D S hsym z k x
  have hRes (i : Fin n) (x : IndependentStars P D n) :
      Integrable (fun p => Real.exp ((1 / 192 : ℝ) *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|))
          ((starMeasure P D (Fin n)).prod (starMeasure P D (Fin n))) ∧
      (∫ p, Real.exp ((1 / 192 : ℝ) *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|)
          ∂(starMeasure P D (Fin n)).prod (starMeasure P D (Fin n))) ≤ K :=
    hres n S i z x
  have hh := hb n hn (fun _ => StarCoordinates P D (Fin n))
    (fun _ => starMeasure P D (Fin n)) F hF hFib hRes
  have hMP := assembleOwnedStars_measurePreserving P D n
  have hmean : (∫ x, F x ∂independentStarMeasure P D n) =
      ∫ x, Y x ∂sampleMeasure P D n :=
    integral_comp_measurePreserving hMP hY.aestronglyMeasurable
  change (∀ s : ℝ, 0 ≤ s → (independentStarMeasure P D n).real
      {x | s ≤ |F x - ∫ y, F y ∂independentStarMeasure P D n|} ≤
        2 * Real.exp (-c * min (s ^ 2 / n) s)) ∧
    Integrable (fun x => (F x - ∫ y, F y ∂independentStarMeasure P D n) ^ 4)
      (independentStarMeasure P D n) ∧
    (∫ x, (F x - ∫ y, F y ∂independentStarMeasure P D n) ^ 4
      ∂independentStarMeasure P D n) ≤ C * (n : ℝ) ^ 2 at hh
  rw [hmean] at hh
  have hcenter : Measurable (fun x => (Y x - ∫ y, Y y ∂sampleMeasure P D n) ^ 4) :=
    (hY.sub measurable_const).pow_const 4
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hevent : (independentStarMeasure P D n).real
        {x | s ≤ |F x - ∫ y, Y y ∂sampleMeasure P D n|} =
        (sampleMeasure P D n).real {x | s ≤ |Y x - ∫ y, Y y ∂sampleMeasure P D n|} := by
      have hset : MeasurableSet {x | s ≤ |Y x - ∫ y, Y y ∂sampleMeasure P D n|} :=
        measurableSet_le measurable_const (hY.sub measurable_const).abs
      have hpre := Measure.map_apply hMP.measurable hset (μ := independentStarMeasure P D n)
      rw [hMP.map_eq] at hpre
      exact (congrArg ENNReal.toReal hpre).symm
    rw [← hevent]
    exact hh.1 s hs
  · exact (hMP.integrable_comp hcenter.aestronglyMeasurable).mp hh.2.1
  · rw [← integral_comp_measurePreserving hMP hcenter.aestronglyMeasurable]
    exact hh.2.2

end EllipticLaw
