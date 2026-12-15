module

public import EllipticLaw.Section4.LocalCriterionSubsequences

/-! # Existence of a weak limit is equivalent to existence of a local pressure limit

This is the analytic portion of Corollary 4.2. The local pressure/potential
comparison is an explicit input; the Brown-measure identification is not supplied
by this theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem weak_limit_of_local_pressure_limit (p : ℕ → ℂ → ℝ)
    (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (μ : ℕ → ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (μ n)) T) atTop (nhds 0))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g) (hLocal : TendstoPlanarLocalL1 p g) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧
      g =ᵐ[(volume : Measure ℂ)] measureLogPotential ν := by
  have hCompact := isCompact_closure_range_of_uniform_logarithmic_tails μ hLogμ hTail
  obtain ⟨ν, _, φ, hφ, hWeakφ⟩ := hCompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have hν := potential_comparison_subsequence_limit p hp μ hLogμ hTail hApprox g hg hLocal hφ ν hWeakφ
  refine ⟨ν, ?_, hν⟩
  apply hCompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n)))
  intro κ _ hκ
  obtain ⟨ψ, hψ, hWeakψ⟩ := hκ.tendsto_subseq
  have hκ' := potential_comparison_subsequence_limit p hp μ hLogμ hTail hApprox g hg hLocal hψ κ hWeakψ
  apply ProbabilityMeasure.toMeasure_injective
  exact logmoment_measure_eq_of_ae_potential_eq (κ : Measure ℂ) (ν : Measure ℂ)
    hκ'.1 hν.1 (hκ'.2.symm.trans hν.2)

theorem exists_weak_limit_iff_exists_local_pressure_limit (p : ℕ → ℂ → ℝ)
    (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (μ : ℕ → ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ T, Tendsto (fun n => planarLocalDistance (p n) (measureLogPotential (μ n)) T) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν)) ↔
      ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1 p g := by
  constructor
  · rintro ⟨ν, hWeak⟩
    have hLogν := weak_limit_logmoment_integrable μ ν hWeak hLogμ hTail
    exact ⟨measureLogPotential ν, logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν,
      (potential_pressure_local_L1_criterion p hp μ ν hLogμ hLogν hTail hApprox).mp hWeak⟩
  · rintro ⟨g, hg, hLocal⟩
    obtain ⟨ν, hWeak, _⟩ := weak_limit_of_local_pressure_limit p hp μ hLogμ hTail hApprox g hg hLocal
    exact ⟨ν, hWeak⟩

theorem exists_weak_limit_iff_exists_permanent_pressure_limit (S : GeneralProfileSequence)
    (hRows : HasLogarithmicRowTails S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n))))
    (μ : ℕ → ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hApprox : ∀ T, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (μ n) T) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν)) ↔
      ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1
        (fun n => permanentPressure (S.S n) (a n)) g := by
  apply exists_weak_limit_iff_exists_local_pressure_limit _ _ μ hLogμ
    (uniformLogarithmicTails_of_row_tails_pressure S hRows a hA (fun n => (μ n : Measure ℂ)) hLogμ hApprox) hApprox
  intro n T
  exact (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) (T + 1)).mono_set
    (Metric.closedBall_subset_ball (by linarith))

end EllipticLaw.Section4
