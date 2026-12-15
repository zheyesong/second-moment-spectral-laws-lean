module

public import EllipticLaw.Section4.PotentialBoundedLipschitz

/-! # Expected local-potential error controls expected bounded-Lipschitz distance -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem mean_boundedLipschitzDist_potential_bound {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : Ω → Measure ℂ) (ν : Measure ℂ)
    [∀ ω, IsProbabilityMeasure (μ ω)] [IsProbabilityMeasure ν]
    (hμ : ∀ ω, ∃ B : ℝ, ∀ᵐ z ∂μ ω, ‖z‖ ≤ B)
    {C : ℝ} (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ C)
    (hDist : Integrable (fun ω => boundedLipschitzDist (μ ω) ν) m)
    {R : ℝ} (hR : 0 < R) (T : ℝ)
    (hBig : Integrable (fun ω => localPotentialDistance (μ ω) ν (T + 1 + R)) m)
    (hSmall : Integrable (fun ω => localPotentialDistance (μ ω) ν (T + 1)) m) :
    (∫ ω, boundedLipschitzDist (μ ω) ν ∂m) ≤ 12 * R + 2 * cutoffDeficit ν T +
      (8 / (Real.pi * R ^ 2)) *
        ((∫ ω, localPotentialDistance (μ ω) ν (T + 1 + R) ∂m) +
          ∫ ω, localPotentialDistance (μ ω) ν (T + 1) ∂m) := by
  have hSum : Integrable (fun ω => localPotentialDistance (μ ω) ν (T + 1 + R) +
      localPotentialDistance (μ ω) ν (T + 1)) m := hBig.add hSmall
  have hMajor : Integrable (fun ω => 12 * R + 2 * cutoffDeficit ν T +
      (8 / (Real.pi * R ^ 2)) *
        (localPotentialDistance (μ ω) ν (T + 1 + R) + localPotentialDistance (μ ω) ν (T + 1))) m :=
    (integrable_const _).add (hSum.const_mul _)
  have hh := integral_mono hDist hMajor (fun ω => by
    obtain ⟨B, hB⟩ := hμ ω
    exact boundedLipschitzDist_potential_bound (μ ω) ν hB hν hR T)
  rw [integral_add (integrable_const _) (hSum.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_add hBig hSmall] at hh
  exact hh

theorem mean_boundedLipschitzDist_tendsto_zero_of_local_potential_distance
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (μ : ℕ → Ω → Measure ℂ) (ν : ℕ → Measure ℂ)
    [∀ n ω, IsProbabilityMeasure (μ n ω)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n ω, ∃ B : ℝ, ∀ᵐ z ∂μ n ω, ‖z‖ ≤ B)
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ B)
    (hDist : ∀ n, Integrable (fun ω => boundedLipschitzDist (μ n ω) (ν n)) m)
    (hInt : ∀ T : ℝ, ∀ᶠ n in atTop, Integrable (fun ω => localPotentialDistance (μ n ω) (ν n) T) m)
    (hLocal : ∀ T : ℝ, Tendsto (fun n => ∫ ω, localPotentialDistance (μ n ω) (ν n) T ∂m) atTop (nhds 0))
    (hTight : UniformCutoffTight ν) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω) (ν n) ∂m) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (integral_nonneg (fun ω => boundedLipschitzDist_nonneg _ _)))
  · intro η hη
    let R := η / 48
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨T, hT⟩ := hTight (η / 8) (by linarith)
    have hL : Tendsto (fun n => (8 / (Real.pi * R ^ 2)) *
        ((∫ ω, localPotentialDistance (μ n ω) (ν n) (T + 1 + R) ∂m) +
          ∫ ω, localPotentialDistance (μ n ω) (ν n) (T + 1) ∂m)) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using!
        ((hLocal (T + 1 + R)).add (hLocal (T + 1))).const_mul (8 / (Real.pi * R ^ 2))
    filter_upwards [hT, hInt (T + 1 + R), hInt (T + 1),
      hL.eventually (eventually_lt_nhds (show 0 < η / 4 by linarith))] with n hn hiBig hiSmall hln
    obtain ⟨C, hC⟩ := hν n
    have hh := mean_boundedLipschitzDist_potential_bound m (μ n) (ν n) (hμ n) hC (hDist n) hR T hiBig hiSmall
    dsimp only [R] at *
    linarith

end EllipticLaw.Section4
