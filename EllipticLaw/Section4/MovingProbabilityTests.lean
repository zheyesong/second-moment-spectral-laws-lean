module
public import EllipticLaw.Section4.FockBrownIdentifiedRandomLimits
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Bounded continuous tests for a moving tight family of comparison laws -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem compact_probability_bounded_test_modulus (K : Set (ProbabilityMeasure ℂ)) (hK : IsCompact K)
    (f : BoundedContinuousFunction ℂ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ K, ∀ μ : ProbabilityMeasure ℂ,
      boundedLipschitzDist (μ : Measure ℂ) (ν : Measure ℂ) < δ →
        |(∫ z, f z ∂μ) - ∫ z, f z ∂ν| < ε := by
  let F := fun μ : LevyProkhorov (ProbabilityMeasure ℂ) => ∫ z, f z ∂μ.toMeasure
  have hF : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f |>.comp
    LevyProkhorov.continuous_toMeasure_probabilityMeasure
  have hKL := hK.image LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  have hU := hKL.uniformContinuousAt_of_continuousAt F (fun _ _ => hF.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨η, hη, hnear⟩ := Metric.mem_uniformity_dist.mp hU
  refine ⟨η ^ 2, sq_pos_of_pos hη, ?_⟩
  intro ν hν μ hBL
  have hLP : dist (LevyProkhorov.ofMeasure ν) (LevyProkhorov.ofMeasure μ) < η := by
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    apply (levyProkhorovDist_le_sqrt_boundedLipschitzDist (ν : Measure ℂ) (μ : Measure ℂ)).trans_lt
    apply (Real.sqrt_lt (boundedLipschitzDist_nonneg (ν : Measure ℂ) (μ : Measure ℂ)) hη.le).mpr
    rwa [boundedLipschitzDist_comm]
  have h := hnear hLP (Set.mem_image_of_mem _ hν)
  simpa only [F, Set.mem_setOf_eq, Real.dist_eq, abs_sub_comm] using h

theorem bounded_test_moving_weak_comparison (μ ν : ℕ → ProbabilityMeasure ℂ)
    (hK : IsCompact (closure (Set.range ν)))
    (hDist : Tendsto (fun n => boundedLipschitzDist (μ n : Measure ℂ) (ν n : Measure ℂ)) atTop (nhds 0)) :
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂μ n) - ∫ z, f z ∂ν n) atTop (nhds 0) := by
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := compact_probability_bounded_test_modulus _ hK f hε
  filter_upwards [hDist.eventually (gt_mem_nhds hδ)] with n hn
  simpa only [Real.dist_eq, sub_zero] using hb (ν n) (subset_closure (Set.mem_range_self n)) (μ n) hn

theorem bounded_test_uniform_linear_bound (K : Set (ProbabilityMeasure ℂ)) (hK : IsCompact K)
    (f : BoundedContinuousFunction ℂ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν ∈ K, ∀ μ : ProbabilityMeasure ℂ,
      |(∫ z, f z ∂μ) - ∫ z, f z ∂ν| ≤ ε + C * boundedLipschitzDist (μ : Measure ℂ) (ν : Measure ℂ) := by
  obtain ⟨δ, hδ, hb⟩ := compact_probability_bounded_test_modulus K hK f hε
  refine ⟨2 * ‖f‖ / δ, by positivity, ?_⟩
  intro ν hν μ
  by_cases h : boundedLipschitzDist (μ : Measure ℂ) (ν : Measure ℂ) < δ
  · have hh := hb ν hν μ h
    have hn := mul_nonneg (show 0 ≤ 2 * ‖f‖ / δ by positivity) (boundedLipschitzDist_nonneg (μ : Measure ℂ) (ν : Measure ℂ))
    linarith
  · have hmax : |(∫ z, f z ∂μ) - ∫ z, f z ∂ν| ≤ 2 * ‖f‖ := by
      have hμ := norm_integral_le_of_norm_le_const (ae_of_all (μ : Measure ℂ) (fun z => f.norm_coe_le_norm z))
      have hν := norm_integral_le_of_norm_le_const (ae_of_all (ν : Measure ℂ) (fun z => f.norm_coe_le_norm z))
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at hμ hν
      exact (abs_sub _ _).trans (by linarith)
    have hc := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ 2 * ‖f‖ / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at hc
    linarith

end EllipticLaw.Section4
