module

public import EllipticLaw.Section4.WeakNonnegativeMoment

/-! # Logarithmic tails control the moment of the weak limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem logmoment_le_logarithmic_tail {r : ℝ} (hr : 1 ≤ r) (w : ℂ) :
    Real.log (1 + ‖w‖ ^ 2) ≤ 2 * Real.log 2 + 2 * Real.log r + 2 * logarithmicTailKernel r w := by
  have hr0 : 0 < r := by linarith
  have hM : 0 < max r ‖w‖ := hr0.trans_le (le_max_left _ _)
  have h₁ := Real.log_le_log (show 0 < 1 + ‖w‖ ^ 2 by positivity)
    (show 1 + ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 by nlinarith [norm_nonneg w])
  have h₂ := Real.log_le_log (show 0 < 1 + ‖w‖ by positivity)
    (show 1 + ‖w‖ ≤ 2 * max r ‖w‖ by linarith [le_max_left r ‖w‖, le_max_right r ‖w‖])
  rw [Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hM.ne'] at h₂
  dsimp only [logarithmicTailKernel]
  norm_num only [Nat.cast_ofNat] at h₁
  linarith

theorem logmoment_integrable_of_logarithmic_tail (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 1 ≤ r) (hi : Integrable (logarithmicTailKernel r) ν) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν := by
  have hMajor : Integrable (fun w => 2 * Real.log 2 + 2 * Real.log r + 2 * logarithmicTailKernel r w) ν :=
    (integrable_const _).add (hi.const_mul 2)
  exact hMajor.mono_nonneg (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all ν (fun w => Real.log_nonneg (by nlinarith [sq_nonneg ‖w‖])))
    (ae_of_all ν (logmoment_le_logarithmic_tail hr))

theorem weak_limit_logmoment_integrable (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν))
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ))) :
    Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν := by
  obtain ⟨r, hr, hN⟩ := hTail 1 zero_lt_one
  have hh := weak_nonnegative_moment_bound μ ν hWeak (logarithmicTailKernel r)
    (logarithmicTailKernel_continuous (by linarith : 0 < r))
    (logarithmicTailKernel_nonneg (by linarith : 0 < r))
    (fun n => logarithmicTailKernel_integrable (μ n : Measure ℂ) (hLogμ n) hr)
    (show 0 ≤ (1 : ℝ) by norm_num) (hN.mono (fun _ hn => hn.le))
  exact logmoment_integrable_of_logarithmic_tail (ν : Measure ℂ) hr hh.1

theorem weak_localPotentialDistance_tendsto_of_uniform_logarithmic_tails
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν))
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ))) (T : ℝ) :
    Tendsto (fun n => localPotentialDistance (μ n) ν T) atTop (nhds 0) :=
  weak_localPotentialDistance_tendsto_of_log_tails μ ν hWeak hLogμ
    (weak_limit_logmoment_integrable μ ν hWeak hLogμ hTail) hTail T

theorem weak_iff_localPotentialDistance_of_logarithmic_tails
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ))) :
    Tendsto μ atTop (nhds ν) ↔
      ∀ T : ℝ, Tendsto (fun n => localPotentialDistance (μ n) ν T) atTop (nhds 0) := by
  constructor
  · exact fun hWeak T => weak_localPotentialDistance_tendsto_of_log_tails μ ν hWeak hLogμ hLogν hTail T
  · intro hLocal
    apply weak_tendsto_of_boundedLipschitzDist_tendsto_zero
    exact logmoment_boundedLipschitzDist_tendsto_zero_of_local_potential_distance
      (fun n => (μ n : Measure ℂ)) (fun _ => (ν : Measure ℂ)) hLogμ (fun _ => hLogν) hLocal
      (uniformCutoffTight_of_weak_tendsto (ν := fun _ => ν) tendsto_const_nhds)

end EllipticLaw.Section4
