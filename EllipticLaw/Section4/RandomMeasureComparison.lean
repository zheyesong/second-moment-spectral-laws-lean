module

public import EllipticLaw.Section4.ScalarPermanentCriterion

/-! # Transferring weak convergence between random and deterministic probability measures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem random_probability_distance_integrable {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsFiniteMeasure m] (μ : Ω → ProbabilityMeasure ℂ)
    (ν : ProbabilityMeasure ℂ) (hm : Measurable (fun ω => boundedLipschitzDist (μ ω : Measure ℂ) (ν : Measure ℂ))) : Integrable (fun ω => boundedLipschitzDist (μ ω : Measure ℂ) (ν : Measure ℂ)) m := by
  apply (integrable_const (2 : ℝ)).mono_nonneg
    hm.aestronglyMeasurable
    (ae_of_all m (fun ω => boundedLipschitzDist_nonneg _ _))
  exact ae_of_all m (fun ω => boundedLipschitzDist_le_two _ _)

theorem mean_random_probability_distance_triangle {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : Ω → ProbabilityMeasure ℂ)
    (hμ : ∀ κ : ProbabilityMeasure ℂ, Measurable (fun ω => boundedLipschitzDist (μ ω : Measure ℂ) (κ : Measure ℂ)))
    (ν κ : ProbabilityMeasure ℂ) :
    (∫ ω, boundedLipschitzDist (μ ω : Measure ℂ) (κ : Measure ℂ) ∂m) ≤
      (∫ ω, boundedLipschitzDist (μ ω : Measure ℂ) (ν : Measure ℂ) ∂m) + boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ) ∧
    boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ) ≤
      (∫ ω, boundedLipschitzDist (μ ω : Measure ℂ) (ν : Measure ℂ) ∂m) +
        ∫ ω, boundedLipschitzDist (μ ω : Measure ℂ) (κ : Measure ℂ) ∂m := by
  have hiν := random_probability_distance_integrable m μ ν (hμ ν)
  have hiκ := random_probability_distance_integrable m μ κ (hμ κ)
  constructor
  · have hh := integral_mono hiκ (hiν.add (integrable_const _))
      (fun ω => boundedLipschitzDist_triangle (μ ω : Measure ℂ) (ν : Measure ℂ) (κ : Measure ℂ))
    have he := integral_add hiν (integrable_const (boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ)))
    simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at he
    exact hh.trans_eq he
  · have hh := integral_mono (integrable_const (boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ)))
      (hiν.add hiκ) (fun ω => by
        change boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ) ≤ boundedLipschitzDist (μ ω : Measure ℂ) (ν : Measure ℂ) + boundedLipschitzDist (μ ω : Measure ℂ) (κ : Measure ℂ)
        have h := abs_boundedLipschitzDist_sub_le (μ ω : Measure ℂ) (ν : Measure ℂ) (κ : Measure ℂ)
        linarith [neg_le_abs (boundedLipschitzDist (μ ω : Measure ℂ) (κ : Measure ℂ) - boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ))])
    have he := integral_add hiν hiκ
    change (∫ _ : Ω, boundedLipschitzDist (ν : Measure ℂ) (κ : Measure ℂ) ∂m) ≤ ∫ ω, (boundedLipschitzDist (μ ω : Measure ℂ) (ν : Measure ℂ) + boundedLipschitzDist (μ ω : Measure ℂ) (κ : Measure ℂ)) ∂m at hh
    rw [he, integral_const, probReal_univ, one_smul] at hh
    exact hh

theorem mean_random_distance_zero_iff_deterministic_weak {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (hμ : ∀ n (κ : ProbabilityMeasure ℂ), Measurable (fun ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ))) (ν : ℕ → ProbabilityMeasure ℂ) (κ : ProbabilityMeasure ℂ)
    (hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) ∂m) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ) ∂m) atTop (nhds 0) ↔
      Tendsto ν atTop (nhds κ) := by
  constructor
  · intro hMean
    apply weak_tendsto_of_boundedLipschitzDist_tendsto_zero
    apply squeeze_zero (fun n => boundedLipschitzDist_nonneg _ _)
      (fun n => (mean_random_probability_distance_triangle m (μ n) (hμ n) (ν n) κ).2)
    simpa only [add_zero] using! hComp.add hMean
  · intro hWeak
    apply squeeze_zero (fun n => integral_nonneg (fun ω => boundedLipschitzDist_nonneg _ _))
      (fun n => (mean_random_probability_distance_triangle m (μ n) (hμ n) (ν n) κ).1)
    simpa only [add_zero] using! hComp.add (boundedLipschitzDist_tendsto_zero_of_weak hWeak)

theorem random_weak_inProbability_iff_deterministic_weak {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (hμ : ∀ n (κ : ProbabilityMeasure ℂ), Measurable (fun ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ))) (ν : ℕ → ProbabilityMeasure ℂ) (κ : ProbabilityMeasure ℂ)
    (hComp : Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) ∂m) atTop (nhds 0)) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ)) atTop (fun _ => 0) ↔
      Tendsto ν atTop (nhds κ) := by
  have hIff := bounded_nonnegative_mean_zero_iff_inMeasure m
    (fun n ω => boundedLipschitzDist (μ n ω : Measure ℂ) (κ : Measure ℂ))
    (fun n => hμ n κ)
    (show 0 ≤ (2 : ℝ) by norm_num) (fun n ω => ⟨boundedLipschitzDist_nonneg _ _, boundedLipschitzDist_le_two _ _⟩)
  exact hIff.symm.trans (mean_random_distance_zero_iff_deterministic_weak m μ hμ ν κ hComp)

end EllipticLaw.Section4
