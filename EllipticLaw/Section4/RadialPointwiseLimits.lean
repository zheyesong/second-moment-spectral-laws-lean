module

public import EllipticLaw.Section4.RadialPressureWeakConvergence

/-! # Pointwise scalar pressure determines each weak subsequential limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem scalar_pressure_tendsto_of_weak (H : ℕ → ℝ → ℝ)
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ t, Tendsto (fun n => H n t - radialLogPressure (μ n) t) atTop (nhds 0)) (t : ℝ) :
    Tendsto (fun n => H n t) atTop (nhds (radialLogPressure ν t)) := by
  simpa only [sub_add_cancel, zero_add] using!
    (hApprox t).add (radialLogPressure_tendsto_of_weak μ ν hWeak hRot hLog hTail t)

theorem scalar_pressure_subsequence_limit (H : ℕ → ℝ → ℝ)
    (μ : ℕ → ProbabilityMeasure ℂ) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ t, Tendsto (fun n => H n t - radialLogPressure (μ n) t) atTop (nhds 0))
    (h : ℝ → ℝ) (hLimit : ∀ t, Tendsto (fun n => H n t) atTop (nhds (h t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto (μ ∘ φ) atTop (nhds ν)) :
    RotationInvariant (ν : Measure ℂ) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧ h = radialLogPressure ν := by
  have hTailφ := hTail.comp_strictMono hφ
  refine ⟨rotationInvariant_of_weak_tendsto (μ ∘ φ) ν (fun n => hRot (φ n)) hWeak,
    weak_limit_logmoment_integrable (μ ∘ φ) ν hWeak (fun n => hLog (φ n)) hTailφ, ?_⟩
  funext t
  exact tendsto_nhds_unique ((hLimit t).comp hφ.tendsto_atTop)
    (scalar_pressure_tendsto_of_weak (H ∘ φ) (μ ∘ φ) ν hWeak
      (fun n => hRot (φ n)) (fun n => hLog (φ n)) hTailφ
      (fun s => (hApprox s).comp hφ.tendsto_atTop) t)

theorem weak_limit_of_pointwise_scalar_pressure (H : ℕ → ℝ → ℝ)
    (μ : ℕ → ProbabilityMeasure ℂ) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ t, Tendsto (fun n => H n t - radialLogPressure (μ n) t) atTop (nhds 0))
    (h : ℝ → ℝ) (hLimit : ∀ t, Tendsto (fun n => H n t) atTop (nhds (h t))) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) ∧ RotationInvariant (ν : Measure ℂ) ∧
      Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν ∧ h = radialLogPressure ν := by
  have hCompact := isCompact_closure_range_of_uniform_logarithmic_tails μ hLog hTail
  obtain ⟨ν, _, φ, hφ, hWeakφ⟩ := hCompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have hν := scalar_pressure_subsequence_limit H μ hRot hLog hTail hApprox h hLimit hφ ν hWeakφ
  refine ⟨ν, ?_, hν⟩
  apply hCompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n)))
  intro κ _ hκ
  obtain ⟨ψ, hψ, hWeakψ⟩ := hκ.tendsto_subseq
  have hκ' := scalar_pressure_subsequence_limit H μ hRot hLog hTail hApprox h hLimit hψ κ hWeakψ
  apply ProbabilityMeasure.toMeasure_injective
  apply rotationInvariant_measure_eq_of_radialPressure_eq_of_logmoment
    (κ : Measure ℂ) (ν : Measure ℂ) hκ'.1 hν.1 hκ'.2.1 hν.2.1
  exact hκ'.2.2.symm.trans hν.2.2

theorem exists_weak_limit_iff_exists_pointwise_scalar_pressure (H : ℕ → ℝ → ℝ)
    (μ : ℕ → ProbabilityMeasure ℂ) (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (hApprox : ∀ t, Tendsto (fun n => H n t - radialLogPressure (μ n) t) atTop (nhds 0)) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν)) ↔
      ∃ h : ℝ → ℝ, ∀ t, Tendsto (fun n => H n t) atTop (nhds (h t)) := by
  constructor
  · rintro ⟨ν, hWeak⟩
    exact ⟨radialLogPressure ν, scalar_pressure_tendsto_of_weak H μ ν hWeak hRot hLog hTail hApprox⟩
  · rintro ⟨h, hLimit⟩
    obtain ⟨ν, hWeak, _⟩ := weak_limit_of_pointwise_scalar_pressure H μ hRot hLog hTail hApprox h hLimit
    exact ⟨ν, hWeak⟩

end EllipticLaw.Section4
