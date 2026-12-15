module

public import EllipticLaw.Section4.DeterminantCorrespondence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Mean bounded-Lipschitz convergence implies convergence in probability -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem nonnegative_mean_zero_implies_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) (f : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (f n) m)
    (hNonneg : ∀ n, ∀ᵐ ω ∂m, 0 ≤ f n ω)
    (hMean : Tendsto (fun n => ∫ ω, f n ω ∂m) atTop (nhds 0)) :
    TendstoInMeasure m f atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have hLp (n : ℕ) : eLpNorm (f n - fun _ => 0) 1 m = ENNReal.ofReal (∫ ω, f n ω ∂m) := by
    have he : (f n - fun _ => 0) = f n := by
      funext ω
      exact sub_zero (f n ω)
    rw [he]
    rw [eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hNonneg n] with ω hω
    exact Real.norm_of_nonneg hω
  simp_rw [hLp]
  simpa only [ENNReal.ofReal_zero] using! ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMean

theorem mean_zeroMeasure_comparison_implies_inProbability
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ∀ n, Measurable (X n))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hMean : Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n) ∂m)
      atTop (nhds 0)) :
    TendstoInMeasure m (fun n ω => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n))
      atTop (fun _ => 0) := by
  apply nonnegative_mean_zero_implies_inMeasure m _ _ _ hMean
  · intro n
    exact random_boundedLipschitzDist_zeroMeasure_integrable m (w n)
      (a := fun _ => a n) measurable_const (hX n) ((ν n).toProbabilityMeasure)
  · intro n
    exact ae_of_all m (fun ω => boundedLipschitzDist_nonneg _ _)

end EllipticLaw.Section4
