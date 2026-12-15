module

public import EllipticLaw.Section4.CutoffTestComparison

/-! # A quantitative local-potential bound for the full bounded-Lipschitz distance -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def localPotentialDistance (μ ν : Measure ℂ) (T : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) T, |measureLogPotential μ z - measureLogPotential ν z|

theorem localPotentialDistance_nonneg (μ ν : Measure ℂ) (T : ℝ) : 0 ≤ localPotentialDistance μ ν T :=
  integral_nonneg (fun z => abs_nonneg _)

theorem boundedLipschitzDist_potential_bound (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B C : ℝ} (hB : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (hC : ∀ᵐ z ∂ν, ‖z‖ ≤ C)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    boundedLipschitzDist μ ν ≤ 12 * R + 2 * cutoffDeficit ν T +
      (8 / (Real.pi * R ^ 2)) *
        (localPotentialDistance μ ν (T + 1 + R) + localPotentialDistance μ ν (T + 1)) := by
  apply ciSup_le
  intro f
  let φ := fun z => f.1 z * compactDiskCutoff T z
  have hsuppχ : ∀ z : ℂ, z ∉ Metric.closedBall (0 : ℂ) (T + 1) → compactDiskCutoff T z = 0 := by
    intro z hz
    apply compactDiskCutoff_eq_zero
    have hn : ¬ ‖z‖ ≤ T + 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using! hz
    exact (lt_of_not_ge hn).le
  have hsuppφ : ∀ z : ℂ, z ∉ Metric.closedBall (0 : ℂ) (T + 1) → φ z = 0 := by
    intro z hz
    simp only [φ, hsuppχ z hz, mul_zero]
  have hχ₁ (z : ℂ) : |compactDiskCutoff T z| ≤ 1 := by
    rw [abs_of_nonneg (compactDiskCutoff_nonneg T z)]
    exact compactDiskCutoff_le_one T z
  let Q := localPotentialDistance μ ν (T + 1 + R) + localPotentialDistance μ ν (T + 1)
  have hφ := compact_lipschitz_test_potential_bound μ ν hB hC hR (T + 1) φ
    (truncated_boundedLipschitzTest_lipschitz T f) (truncated_boundedLipschitzTest_bound T f) hsuppφ
  have hχ := compact_lipschitz_test_potential_bound μ ν hB hC hR (T + 1) (compactDiskCutoff T)
    (compactDiskCutoff_lipschitz T) hχ₁ hsuppχ
  have hφ' : |(∫ z, f.1 z * compactDiskCutoff T z ∂μ) - ∫ z, f.1 z * compactDiskCutoff T z ∂ν| ≤
      8 * R + (4 / (Real.pi * R ^ 2)) * Q := by
    simpa only [φ, NNReal.coe_ofNat, show (4 : ℝ) * 2 = 8 by norm_num, Q, localPotentialDistance] using! hφ
  have hχ' : |(∫ z, compactDiskCutoff T z ∂μ) - ∫ z, compactDiskCutoff T z ∂ν| ≤
      4 * R + (4 / (Real.pi * R ^ 2)) * Q := by
    simpa only [NNReal.coe_one, mul_one, localPotentialDistance] using! hχ
  have hh := cutoff_test_triangle μ ν T f hφ' hχ'
  change |(∫ z, f.1 z ∂μ) - ∫ z, f.1 z ∂ν| ≤
    12 * R + 2 * cutoffDeficit ν T + (8 / (Real.pi * R ^ 2)) * Q
  exact hh.trans_eq (by ring)

/-- Uniform tightness in the concrete cutoff form used by the comparison. -/
def UniformCutoffTight (ν : ℕ → Measure ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T : ℝ, ∀ᶠ n in atTop, cutoffDeficit (ν n) T < η

theorem boundedLipschitzDist_tendsto_zero_of_local_potential_distance
    (μ ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂μ n, ‖z‖ ≤ B)
    (hν : ∀ n, ∃ B : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ B)
    (hLocal : ∀ T : ℝ, Tendsto (fun n => localPotentialDistance (μ n) (ν n) T) atTop (nhds 0))
    (hTight : UniformCutoffTight ν) :
    Tendsto (fun n => boundedLipschitzDist (μ n) (ν n)) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (boundedLipschitzDist_nonneg _ _))
  · intro η hη
    let R := η / 48
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨T, hT⟩ := hTight (η / 8) (by linarith)
    have hL : Tendsto (fun n => (8 / (Real.pi * R ^ 2)) *
        (localPotentialDistance (μ n) (ν n) (T + 1 + R) + localPotentialDistance (μ n) (ν n) (T + 1)))
        atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using!
        ((hLocal (T + 1 + R)).add (hLocal (T + 1))).const_mul (8 / (Real.pi * R ^ 2))
    filter_upwards [hT, hL.eventually (eventually_lt_nhds (show 0 < η / 4 by linarith))] with n hn hln
    obtain ⟨B, hB⟩ := hμ n
    obtain ⟨C, hC⟩ := hν n
    have hh := boundedLipschitzDist_potential_bound (μ n) (ν n) hB hC hR T
    dsimp only [R] at hh
    linarith

end EllipticLaw.Section4
