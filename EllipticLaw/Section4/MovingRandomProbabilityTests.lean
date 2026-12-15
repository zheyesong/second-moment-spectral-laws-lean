module
public import EllipticLaw.Section4.MovingProbabilityTests

/-! # Mean and probabilistic bounded-continuous comparison against a moving compact family -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω]

theorem probability_bounded_test_difference_bound (μ ν : ProbabilityMeasure ℂ)
    (f : BoundedContinuousFunction ℂ ℝ) : |(∫ z, f z ∂μ) - ∫ z, f z ∂ν| ≤ 2 * ‖f‖ := by
  have hμ := norm_integral_le_of_norm_le_const (ae_of_all (μ : Measure ℂ) (fun z => f.norm_coe_le_norm z))
  have hν := norm_integral_le_of_norm_le_const (ae_of_all (ν : Measure ℂ) (fun z => f.norm_coe_le_norm z))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hμ hν
  exact (abs_sub _ _).trans (by linarith)

theorem moving_probability_test_error_integrable (m : Measure Ω) [IsFiniteMeasure m]
    (μ : Ω → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ) (f : BoundedContinuousFunction ℂ ℝ)
    (hm : Measurable (fun ω => ∫ z, f z ∂μ ω)) :
    Integrable (fun ω => |(∫ z, f z ∂μ ω) - ∫ z, f z ∂ν|) m := by
  apply (integrable_const (2 * ‖f‖)).mono_nonneg (hm.sub measurable_const).abs.aestronglyMeasurable
    (ae_of_all _ (fun _ => abs_nonneg _))
  exact ae_of_all _ (fun ω => probability_bounded_test_difference_bound (μ ω) ν f)

theorem mean_bounded_test_tendsto_of_mean_boundedLipschitz
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (ν : ℕ → ProbabilityMeasure ℂ) (hK : IsCompact (closure (Set.range ν)))
    (hm : ∀ n, Measurable (fun ω => boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ)))
    (hMean : Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) ∂m) atTop (nhds 0))
    (f : BoundedContinuousFunction ℂ ℝ) (hTest : ∀ n, Measurable (fun ω => ∫ z, f z ∂μ n ω)) :
    Tendsto (fun n => ∫ ω, |(∫ z, f z ∂μ n ω) - ∫ z, f z ∂ν n| ∂m) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hb⟩ := bounded_test_uniform_linear_bound _ hK f (half_pos hε)
  have hlim : Tendsto (fun n => C * ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) ∂m)
      atTop (nhds 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hMean
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hBL := random_probability_distance_integrable m (μ n) (ν n) (hm n)
  have hi := moving_probability_test_error_integrable m (μ n) (ν n) f (hTest n)
  have h := integral_mono hi ((integrable_const (ε / 2)).add (hBL.const_mul C))
    (fun ω => hb (ν n) (subset_closure (Set.mem_range_self n)) (μ n ω))
  change (∫ ω, |(∫ z, f z ∂μ n ω) - ∫ z, f z ∂ν n| ∂m) ≤
    ∫ ω, (ε / 2 + C * boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ)) ∂m at h
  rw [integral_add (integrable_const _) (hBL.const_mul C), integral_const, probReal_univ, one_smul,
    integral_const_mul] at h
  have hnon : 0 ≤ ∫ ω, |(∫ z, f z ∂μ n ω) - ∫ z, f z ∂ν n| ∂m := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  linarith

theorem bounded_test_inProbability_of_mean_boundedLipschitz
    (m : Measure Ω) [IsProbabilityMeasure m] (μ : ℕ → Ω → ProbabilityMeasure ℂ)
    (ν : ℕ → ProbabilityMeasure ℂ) (hK : IsCompact (closure (Set.range ν)))
    (hm : ∀ n, Measurable (fun ω => boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ)))
    (hMean : Tendsto (fun n => ∫ ω, boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ) ∂m) atTop (nhds 0))
    (f : BoundedContinuousFunction ℂ ℝ) (hTest : ∀ n, Measurable (fun ω => ∫ z, f z ∂μ n ω)) :
    TendstoInMeasure m (fun n ω => (∫ z, f z ∂μ n ω) - ∫ z, f z ∂ν n) atTop (fun _ => 0) := by
  have h := nonnegative_mean_zero_implies_inMeasure m
    (fun n ω => |(∫ z, f z ∂μ n ω) - ∫ z, f z ∂ν n|)
    (fun n => moving_probability_test_error_integrable m (μ n) (ν n) f (hTest n))
    (fun _ => ae_of_all _ (fun _ => abs_nonneg _))
    (mean_bounded_test_tendsto_of_mean_boundedLipschitz m μ ν hK hm hMean f hTest)
  rw [tendstoInMeasure_iff_norm] at h ⊢
  simpa only [Real.norm_eq_abs, sub_zero, abs_abs] using h

theorem ae_all_bounded_tests_of_ae_boundedLipschitz
    (m : Measure Ω) (μ : ℕ → Ω → ProbabilityMeasure ℂ) (ν : ℕ → ProbabilityMeasure ℂ)
    (hK : IsCompact (closure (Set.range ν)))
    (hDist : ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (μ n ω : Measure ℂ) (ν n : Measure ℂ)) atTop (nhds 0)) :
    ∀ᵐ ω ∂m, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∫ z, f z ∂μ n ω) - ∫ z, f z ∂ν n) atTop (nhds 0) := by
  filter_upwards [hDist] with ω hω
  exact bounded_test_moving_weak_comparison (fun n => μ n ω) ν hK hω

end EllipticLaw.Section4
