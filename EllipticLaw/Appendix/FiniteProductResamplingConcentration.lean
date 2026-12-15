module

public import EllipticLaw.Appendix.FutureAveragingConcentration

/-! # Bernstein concentration and fourth moments from finite-product resampling -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem finite_product_concentration_of_resampling (q K : ℝ) (hq : 0 < q) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (E : Fin N → Type) [∀ i, MeasurableSpace (E i)]
      (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
      (F : ((i : Fin N) → E i) → ℝ), Measurable F →
      (∀ k x, Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ)) →
      (∀ (i : Fin N) (x : (j : Fin N) → E j),
        Integrable (fun p : E i × E i => Real.exp (q *
          |F (Function.update x i p.1) - F (Function.update x i p.2)|)) ((μ i).prod (μ i)) ∧
        (∫ p : E i × E i, Real.exp (q *
          |F (Function.update x i p.1) - F (Function.update x i p.2)|) ∂(μ i).prod (μ i)) ≤ K) →
      (∀ s : ℝ, 0 ≤ s → (Measure.pi μ).real {x | s ≤ |F x - ∫ y, F y ∂Measure.pi μ|} ≤
        2 * Real.exp (-c * min (s ^ 2 / N) s)) ∧
      Integrable (fun x => (F x - ∫ y, F y ∂Measure.pi μ) ^ 4) (Measure.pi μ) ∧
      (∫ x, (F x - ∫ y, F y ∂Measure.pi μ) ^ 4 ∂Measure.pi μ) ≤ C * (N : ℝ) ^ 2 := by
  let A := 8 * K / q ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨c, C, hc, hC, hb⟩ := bernstein_dimension_bounds A (q / 2) hA (by positivity)
  refine ⟨c, C, hc, hC, ?_⟩
  intro N hN E _ μ _ F hF hFib hRes
  apply hb ((i : Fin N) → E i) (Measure.pi μ) (fun x => F x - ∫ y, F y ∂Measure.pi μ)
    (hF.sub measurable_const) N (by exact_mod_cast hN)
  intro t ht
  have hh := finite_product_local_mgf_of_resampling μ hF hFib hq hK.le hRes ht
  refine ⟨hh.1, ?_⟩
  convert hh.2 using 1
  congr 1
  dsimp only [A]
  ring

end EllipticLaw
