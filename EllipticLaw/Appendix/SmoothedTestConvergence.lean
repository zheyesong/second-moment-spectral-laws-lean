module

public import EllipticLaw.Appendix.SmoothedTestPotential
public import EllipticLaw.Appendix.LocalL1Radius

/-! # Local L1 potentials imply convergence of every fixed smoothed compact test -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem smoothed_test_tendsto_of_local_potentials
    (μ : ℕ → Measure ℂ) (ν : Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂μ n, ‖w‖ ≤ B) (hν : ∃ B : ℝ, ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hKernelμ : ∀ (n : ℕ) (z : ℂ), Integrable (fun w => Real.log ‖z - w‖) (μ n))
    (hKernelν : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) ν)
    (hlocal : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |measureLogPotential (μ n) z - measureLogPotential ν z|) atTop (nhds 0))
    {R : ℝ} (hR : 0 < R) (φ : ℂ → ℝ) (hφ : Continuous φ)
    (T M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, |φ z| ≤ M)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0) :
    Tendsto (fun n => ∫ w, diskKernelSmoothTest R φ w ∂μ n)
      atTop (nhds (∫ w, diskKernelSmoothTest R φ w ∂ν)) := by
  obtain ⟨C, hC⟩ := hν
  let F : ℕ → ℂ → ℝ := fun n z => measureLogPotential (μ n) z - measureLogPotential ν z
  have hm (n : ℕ) : Measurable (F n) := (measureLogPotential_measurable (μ n)).sub (measureLogPotential_measurable ν)
  have hi (n : ℕ) (t : ℝ) : IntegrableOn (F n) (Metric.closedBall (0 : ℂ) t) := by
    obtain ⟨B, hB⟩ := hμ n
    exact (compact_measureLogPotential_local_integrable (μ n) hB t).sub
      (compact_measureLogPotential_local_integrable ν hC t)
  have ht (t : ℝ) : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) t, |F n z|) atTop (nhds 0) :=
    local_L1_real_radius_of_integer F (fun n r => hi n r) hlocal t
  have hlin : Tendsto (fun n => ∫ z : ℂ, φ z * (diskAverage R (F n) z - F n z)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := ((ht (T + R)).add (ht T)).const_mul M
    apply squeeze_zero (fun n => abs_nonneg _) _ (by simpa using! hh)
    intro n
    exact (diskAverage_compact_test_bound hR T M hM0 φ (F n) hφ.measurable (hm n) hM hsupp (hi n (T + R))).2
  rw [← tendsto_sub_nhds_zero_iff]
  have hh := hlin.const_mul (4 / (Real.pi * R ^ 2))
  simp only [mul_zero] at hh
  apply hh.congr'
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨B, hB⟩ := hμ n
  exact (compact_measure_smoothed_test_difference (μ n) ν hB hC hR (hKernelμ n) hKernelν
    φ hφ T M hM0 hM hsupp).symm

end EllipticLaw
