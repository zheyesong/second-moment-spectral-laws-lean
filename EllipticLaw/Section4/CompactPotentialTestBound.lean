module

public import EllipticLaw.Section4.CompactPotentialDuality

/-! # A uniform finite local-potential bound for compact Lipschitz tests -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem compact_lipschitz_test_potential_bound (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B C : ℝ} (hB : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (hC : ∀ᵐ z ∂ν, ‖z‖ ≤ C)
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
    (compact_measureLogPotential_local_integrable μ hB _).sub
      (compact_measureLogPotential_local_integrable ν hC _)
  have hTest := diskAverage_compact_test_bound hR T 1 zero_le_one φ F hφ.continuous.measurable hm hφ₁ hsupp hi
  have hExact := compact_measure_smoothed_difference μ ν hB hC hR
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

end EllipticLaw.Section4
