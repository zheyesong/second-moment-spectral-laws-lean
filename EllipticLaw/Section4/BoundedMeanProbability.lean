module

public import EllipticLaw.Section4.LogMomentMeanComparison

/-! # Bounded nonnegative errors: mean convergence is equivalent to convergence in probability -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem bounded_nonnegative_inMeasure_implies_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (f : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (f n)) {C : ℝ} (hC : 0 ≤ C)
    (hBounds : ∀ n ω, 0 ≤ f n ω ∧ f n ω ≤ C)
    (hProb : TendstoInMeasure m f atTop (fun _ => 0)) :
    Tendsto (fun n => ∫ ω, f n ω ∂m) atTop (nhds 0) := by
  have hi (n : ℕ) : Integrable (f n) m :=
    (integrable_const C).mono_nonneg (hm n).aestronglyMeasurable
      (ae_of_all m (fun ω => (hBounds n ω).1)) (ae_of_all m (fun ω => (hBounds n ω).2))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (integral_nonneg (fun ω => (hBounds n ω).1)))
  · intro η hη
    let ε := η / 2
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let A := fun n => {ω | ε ≤ dist (f n ω) 0}
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const ((hm n).dist measurable_const)
    have hP : Tendsto (fun n => C * m.real (A n)) atTop (nhds 0) := by
      simpa only [mul_zero, A] using!
        ((tendstoInMeasure_iff_measureReal_dist.mp hProb) ε hε).const_mul C
    filter_upwards [hP.eventually (eventually_lt_nhds hε)] with n hn
    have hInd : Integrable ((A n).indicator (fun _ => (1 : ℝ))) m :=
      (integrable_const (1 : ℝ)).indicator (hA n)
    have hMajor : Integrable (fun ω => ε + C * (A n).indicator (fun _ => (1 : ℝ)) ω) m :=
      (integrable_const ε).add (hInd.const_mul C)
    have hLe (ω : Ω) : f n ω ≤ ε + C * (A n).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hω : ω ∈ A n
      · rw [Set.indicator_of_mem hω, mul_one]
        linarith [(hBounds n ω).2]
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        have hlt : dist (f n ω) 0 < ε := lt_of_not_ge hω
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hBounds n ω).1] at hlt
        exact hlt.le
    have hh := integral_mono (hi n) hMajor hLe
    change (∫ ω, f n ω ∂m) ≤ ∫ ω, (ε + C * (A n).indicator (fun _ => (1 : ℝ)) ω) ∂m at hh
    rw [integral_add (integrable_const ε) (hInd.const_mul C), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator (hA n), integral_const, smul_eq_mul, mul_one] at hh
    simp only [Measure.real, Measure.restrict_apply_univ] at hn hh
    dsimp only [ε] at *
    linarith

theorem bounded_nonnegative_mean_zero_iff_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (f : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (f n)) {C : ℝ} (hC : 0 ≤ C)
    (hBounds : ∀ n ω, 0 ≤ f n ω ∧ f n ω ≤ C) :
    Tendsto (fun n => ∫ ω, f n ω ∂m) atTop (nhds 0) ↔
      TendstoInMeasure m f atTop (fun _ => 0) := by
  constructor
  · intro hMean
    apply nonnegative_mean_zero_implies_inMeasure m f _ _ hMean
    · intro n
      exact (integrable_const C).mono_nonneg (hm n).aestronglyMeasurable
        (ae_of_all m (fun ω => (hBounds n ω).1)) (ae_of_all m (fun ω => (hBounds n ω).2))
    · exact fun n => ae_of_all m (fun ω => (hBounds n ω).1)
  · exact bounded_nonnegative_inMeasure_implies_mean_zero m f hm hC hBounds

theorem mean_zeroMeasure_comparison_iff_inProbability
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)] :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n) ∂m)
      atTop (nhds 0) ↔
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n))
      atTop (fun _ => 0) := by
  have hm (n : ℕ) : Measurable (fun ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n)) := by
    have hPair : Measurable (fun ω => (a n, X n ω)) := measurable_const.prodMk (hX n)
    change Measurable ((fun p : (Fin (n + 1) → ℂ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
      boundedLipschitzDist (zeroMeasure (w n) p.1 p.2) (ν n)) ∘ (fun ω => (a n, X n ω)))
    exact (measurable_boundedLipschitzDist_zeroMeasure (w n) ((ν n).toProbabilityMeasure)).comp hPair
  exact bounded_nonnegative_mean_zero_iff_inMeasure m _ hm (show 0 ≤ (2 : ℝ) by norm_num)
    (fun n ω => ⟨boundedLipschitzDist_nonneg _ _, boundedLipschitzDist_le_two _ _⟩)

end EllipticLaw.Section4
