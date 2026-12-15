module

public import EllipticLaw.Section4.DiskPotentialDensity

/-! # Recovering a measure as a weak limit of densities determined by its potential -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem integral_diskPotentialProbabilityMeasure (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) (φ : ℂ → ℝ) (hφ : Continuous φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    (∫ z, φ z ∂(diskPotentialProbabilityMeasure ν hR : Measure ℂ)) = ∫ w, diskKernelSmoothTest R φ w ∂ν := by
  change (∫ z, φ z ∂diskPotentialMeasure ν R) = _
  unfold diskPotentialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (diskPotentialDensity_measurable ν R).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ z : ℂ, φ z * diskPotentialDensity ν R z := by
      apply integral_congr_ae
      filter_upwards [ae_diskPotentialDensity_nonneg ν hR] with z hz
      rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_comm]
    _ = _ := diskKernel_test_duality ν hR φ hφ hM

theorem boundedLipschitzDist_diskPotential_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) :
    boundedLipschitzDist (diskPotentialProbabilityMeasure ν hR : Measure ℂ) ν ≤ 2 * R := by
  apply ciSup_le
  intro f
  have hBound (z : ℂ) : |f.1 z| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using! (f.1.norm_coe_le_norm z).trans f.2.1
  rw [integral_diskPotentialProbabilityMeasure ν hR f.1 f.1.continuous hBound]
  have hh := probability_integral_abs_error_le ν
    (diskKernelSmoothTest_integrable_measure ν hR f.1 f.1.continuous hBound)
    (bounded_real_function_integrable ν f.1 f.1.continuous.measurable 1 hBound)
    (diskKernelSmoothTest_lipschitz_error hR f.1 f.2.2 hBound)
  simpa only [NNReal.coe_one, mul_one] using! hh

theorem diskPotentialProbabilityMeasure_tendsto (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hZero : Tendsto R atTop (nhds 0)) :
    Tendsto (fun n => diskPotentialProbabilityMeasure ν (hR n)) atTop (nhds ν.toProbabilityMeasure) := by
  apply weak_tendsto_of_boundedLipschitzDist_tendsto_zero
  apply squeeze_zero (fun n => boundedLipschitzDist_nonneg _ _)
    (fun n => boundedLipschitzDist_diskPotential_bound ν (hR n))
  simpa only [mul_zero] using! hZero.const_mul 2

theorem logmoment_potential_recovery_test (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hZero : Tendsto R atTop (nhds 0))
    {K : NNReal} (φ : ℂ → ℝ) (hφ : LipschitzWith K φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    Tendsto (fun n => (4 / (Real.pi * R n ^ 2)) * ∫ z : ℂ, φ z *
      (diskAverage (R n) (measureLogPotential ν) z - measureLogPotential ν z))
      atTop (nhds (∫ z, φ z ∂ν)) := by
  have hError (n : ℕ) : |((4 / (Real.pi * R n ^ 2)) * ∫ z : ℂ, φ z *
      (diskAverage (R n) (measureLogPotential ν) z - measureLogPotential ν z)) - ∫ z, φ z ∂ν| ≤
      2 * (K : ℝ) * R n := by
    rw [← logmoment_measure_smoothed_test_potential ν hLog (hR n) φ hφ.continuous hM]
    exact probability_integral_abs_error_le ν
      (diskKernelSmoothTest_integrable_measure ν (hR n) φ hφ.continuous hM)
      (bounded_real_function_integrable ν φ hφ.continuous.measurable M hM)
      (diskKernelSmoothTest_lipschitz_error (hR n) φ hφ hM)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : Tendsto (fun n => 2 * (K : ℝ) * R n) atTop (nhds 0) := by
    simpa only [mul_zero] using! hZero.const_mul (2 * (K : ℝ))
  filter_upwards [hz.eventually (eventually_lt_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hError n).trans_lt hn

end EllipticLaw.Section4
