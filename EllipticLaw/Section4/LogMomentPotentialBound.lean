module

public import EllipticLaw.Section4.LogMomentPotentialDuality

/-! # A local-potential test bound for laws with a positive logarithmic moment -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem logmoment_lipschitz_test_potential_bound (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    {R : ℝ} (hR : 0 < R) (T : ℝ) {K : NNReal}
    (φ : ℂ → ℝ) (hφ : LipschitzWith K φ) (hφ₁ : ∀ z, |φ z| ≤ 1)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0) :
    |(∫ z, φ z ∂μ) - ∫ z, φ z ∂ν| ≤ 4 * (K : ℝ) * R +
      (4 / (Real.pi * R ^ 2)) *
        ((∫ z in Metric.closedBall (0 : ℂ) (T + R), |measureLogPotential μ z - measureLogPotential ν z|) +
          ∫ z in Metric.closedBall (0 : ℂ) T, |measureLogPotential μ z - measureLogPotential ν z|) := by
  let F := fun z => measureLogPotential μ z - measureLogPotential ν z
  have hm : Measurable F := (measureLogPotential_measurable μ).sub (measureLogPotential_measurable ν)
  have hi : IntegrableOn F (Metric.closedBall (0 : ℂ) (T + R)) :=
    (logmoment_measureLogPotential_local_integrable μ hLogμ _).sub
      (logmoment_measureLogPotential_local_integrable ν hLogν _)
  have hTest := diskAverage_compact_test_bound hR T 1 zero_le_one φ F hφ.continuous.measurable hm hφ₁ hsupp hi
  have hExact := logmoment_measure_smoothed_difference μ ν hLogμ hLogν hR
    φ hφ.continuous T 1 zero_le_one hφ₁ hsupp
  have hSmooth : |(∫ z, diskKernelSmoothTest R φ z ∂μ) - ∫ z, diskKernelSmoothTest R φ z ∂ν| ≤
      (4 / (Real.pi * R ^ 2)) *
        ((∫ z in Metric.closedBall (0 : ℂ) (T + R), |F z|) +
          ∫ z in Metric.closedBall (0 : ℂ) T, |F z|) := by
    rw [hExact, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / (Real.pi * R ^ 2))]
    simpa only [one_mul, F, Pi.sub_apply] using!
      mul_le_mul_of_nonneg_left hTest.2 (by positivity : 0 ≤ 4 / (Real.pi * R ^ 2))
  have hφi (η : Measure ℂ) [IsProbabilityMeasure η] : Integrable φ η :=
    bounded_real_function_integrable η φ hφ.continuous.measurable 1 hφ₁
  have herr (η : Measure ℂ) [IsProbabilityMeasure η] :
      |(∫ z, diskKernelSmoothTest R φ z ∂η) - ∫ z, φ z ∂η| ≤ 2 * (K : ℝ) * R :=
    probability_integral_abs_error_le η
      (diskKernelSmoothTest_integrable_measure η hR φ hφ.continuous hφ₁)
      (hφi η) (diskKernelSmoothTest_lipschitz_error hR φ hφ hφ₁)
  have ht₁ := abs_sub_le (∫ z, φ z ∂μ) (∫ z, diskKernelSmoothTest R φ z ∂μ) (∫ z, φ z ∂ν)
  have ht₂ := abs_sub_le (∫ z, diskKernelSmoothTest R φ z ∂μ)
    (∫ z, diskKernelSmoothTest R φ z ∂ν) (∫ z, φ z ∂ν)
  rw [abs_sub_comm (∫ z, φ z ∂μ) (∫ z, diskKernelSmoothTest R φ z ∂μ)] at ht₁
  have he₁ := herr μ
  have he₂ := herr ν
  change |(∫ z, φ z ∂μ) - ∫ z, φ z ∂ν| ≤ 4 * (K : ℝ) * R +
    (4 / (Real.pi * R ^ 2)) *
      ((∫ z in Metric.closedBall (0 : ℂ) (T + R), |F z|) +
        ∫ z in Metric.closedBall (0 : ℂ) T, |F z|)
  linarith


theorem logmoment_boundedLipschitzDist_potential_bound (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hLogμ : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) μ)
    (hLogν : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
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
  have hφ := logmoment_lipschitz_test_potential_bound μ ν hLogμ hLogν hR (T + 1) φ
    (truncated_boundedLipschitzTest_lipschitz T f) (truncated_boundedLipschitzTest_bound T f) hsuppφ
  have hχ := logmoment_lipschitz_test_potential_bound μ ν hLogμ hLogν hR (T + 1) (compactDiskCutoff T)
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

theorem logmoment_boundedLipschitzDist_tendsto_zero_of_local_potential_distance
    (μ ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hν : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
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
    have hh := logmoment_boundedLipschitzDist_potential_bound (μ n) (ν n) (hμ n) (hν n) hR T
    dsimp only [R] at hh
    linarith

end EllipticLaw.Section4
