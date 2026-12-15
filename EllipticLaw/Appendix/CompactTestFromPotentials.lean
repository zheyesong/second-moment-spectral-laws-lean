module

public import EllipticLaw.Appendix.SmoothedTestConvergence
public import EllipticLaw.Appendix.BoundedTestIntegrals

/-! # Local L1 logarithmic potentials determine all compact continuous test limits -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem compact_uniform_test_tendsto_of_local_potentials
    (μ : ℕ → Measure ℂ) (ν : Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂μ n, ‖w‖ ≤ B) (hν : ∃ B : ℝ, ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hKernelμ : ∀ (n : ℕ) (z : ℂ), Integrable (fun w => Real.log ‖z - w‖) (μ n))
    (hKernelν : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) ν)
    (hlocal : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |measureLogPotential (μ n) z - measureLogPotential ν z|) atTop (nhds 0))
    (φ : ℂ → ℝ) (hφ : UniformContinuous φ)
    (T M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, |φ z| ≤ M)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0) :
    Tendsto (fun n => ∫ w, φ w ∂μ n) atTop (nhds (∫ w, φ w ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, happ⟩ := diskKernelSmoothTest_uniform_approximation φ hφ hM (ε / 3) (by linarith)
  let R := δ / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRδ : R < δ := by dsimp [R]; linarith
  have hsmooth := smoothed_test_tendsto_of_local_potentials μ ν hμ hν hKernelμ hKernelν hlocal
    hR φ hφ.continuous T M hM0 hM hsupp
  have hφi (η : Measure ℂ) [IsProbabilityMeasure η] : Integrable φ η :=
    bounded_real_function_integrable η φ hφ.continuous.measurable M hM
  have herr (η : Measure ℂ) [IsProbabilityMeasure η] :
      |(∫ w, diskKernelSmoothTest R φ w ∂η) - ∫ w, φ w ∂η| ≤ ε / 3 :=
    probability_integral_abs_error_le η (diskKernelSmoothTest_integrable_measure η hR φ hφ.continuous hM)
      (hφi η) (happ R hR hRδ)
  filter_upwards [(Metric.tendsto_nhds.mp hsmooth) (ε / 3) (by linarith)] with n hn
  have hn' : |(∫ w, diskKernelSmoothTest R φ w ∂μ n) - ∫ w, diskKernelSmoothTest R φ w ∂ν| < ε / 3 := by
    simpa only [Real.dist_eq] using! hn
  have h1 := herr (μ n)
  have h2 := herr ν
  rw [Real.dist_eq]
  have ht1 := abs_sub_le (∫ w, φ w ∂μ n) (∫ w, diskKernelSmoothTest R φ w ∂μ n) (∫ w, φ w ∂ν)
  have ht2 := abs_sub_le (∫ w, diskKernelSmoothTest R φ w ∂μ n) (∫ w, diskKernelSmoothTest R φ w ∂ν) (∫ w, φ w ∂ν)
  rw [abs_sub_comm (∫ w, φ w ∂μ n) (∫ w, diskKernelSmoothTest R φ w ∂μ n)] at ht1
  linarith

theorem continuous_compact_test_tendsto_of_local_potentials
    (μ : ℕ → Measure ℂ) (ν : Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hμ : ∀ n, ∃ B : ℝ, ∀ᵐ w ∂μ n, ‖w‖ ≤ B) (hν : ∃ B : ℝ, ∀ᵐ w ∂ν, ‖w‖ ≤ B)
    (hKernelμ : ∀ (n : ℕ) (z : ℂ), Integrable (fun w => Real.log ‖z - w‖) (μ n))
    (hKernelν : ∀ z : ℂ, Integrable (fun w => Real.log ‖z - w‖) ν)
    (hlocal : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |measureLogPotential (μ n) z - measureLogPotential ν z|) atTop (nhds 0))
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hsupport : HasCompactSupport φ) :
    Tendsto (fun n => ∫ w, φ w ∂μ n) atTop (nhds (∫ w, φ w ∂ν)) := by
  have hU := hsupport.uniformContinuous_of_continuous hφ
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hsupport
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  have hK : IsCompact (tsupport φ) := hsupport
  obtain ⟨T, hT, hTB⟩ := hK.isBounded.exists_pos_norm_le
  apply compact_uniform_test_tendsto_of_local_potentials μ ν hμ hν hKernelμ hKernelν hlocal
    φ hU T M hM0 (fun z => by simpa only [Real.norm_eq_abs] using! hM z)
  intro z hz
  by_contra hne
  have hs : z ∈ tsupport φ := subset_tsupport φ hne
  apply hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using! hTB z hs

end EllipticLaw
