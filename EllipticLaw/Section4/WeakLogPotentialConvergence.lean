module

public import EllipticLaw.Section4.TruncatedPotentialTriangle

/-! # The local-potential convergence step in Corollary 4.2 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem weak_localPotentialDistance_tendsto_of_log_tails
    (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν))
    (hLogμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ))) (T : ℝ) :
    Tendsto (fun n => localPotentialDistance (μ n) ν T) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (localPotentialDistance_nonneg _ _ _))
  · intro η hη
    let δ := min 1 (η / (8 * Real.pi))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδSmall : Real.pi * δ ^ 2 ≤ η / 8 := by
      have hD : δ ≤ η / (8 * Real.pi) := min_le_right _ _
      have hM := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi)).mp hD
      have hSq : δ ^ 2 ≤ δ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hSq Real.pi_pos.le]
    let A := (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) T)
    have hA : 0 ≤ A := ENNReal.toReal_nonneg
    let ε := η / (8 * (A + 1))
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hAε : A * ε ≤ η / 8 := by
      have he : (8 * (A + 1)) * ε = η := by
        dsimp only [ε]
        field_simp
      nlinarith [mul_nonneg hA hε.le]
    obtain ⟨r, hr, hTr, hνr, hμr⟩ := uniformLogarithmicTails_common_radius
      (fun n => (μ n : Measure ℂ)) (ν : Measure ℂ) hLogμ hLogν hTail T hε
    have hMid := weak_truncatedLogPotential_local_L1_tendsto μ ν hWeak hδ hδ1 hr T
    filter_upwards [hμr, hMid.eventually (eventually_lt_nhds (show 0 < η / 4 by positivity))] with n hn hmn
    have hTailSmall : A * ((∫ w, logarithmicTailKernel r w ∂(μ n : Measure ℂ)) +
        ∫ w, logarithmicTailKernel r w ∂(ν : Measure ℂ)) ≤ η / 4 := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add hn.le hνr.le) hA
      nlinarith
    have hh := localPotentialDistance_truncation_bound (μ n : Measure ℂ) (ν : Measure ℂ)
      (hLogμ n) hLogν hδ hδ1 hr T hTr
    change localPotentialDistance (μ n) ν T ≤ Real.pi * δ ^ 2 +
      A * ((∫ w, logarithmicTailKernel r w ∂(μ n : Measure ℂ)) +
        ∫ w, logarithmicTailKernel r w ∂(ν : Measure ℂ)) + _ at hh
    linarith

end EllipticLaw.Section4
