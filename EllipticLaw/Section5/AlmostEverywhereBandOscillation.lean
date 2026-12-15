module

public import EllipticLaw.Section5.BandOscillationAtContinuity

/-! # Vanishing mean band oscillation for bounded almost-everywhere continuous envelopes -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem ae_continuous_band_average_oscillation (b : ℝ → ℝ) (W : ℕ → ℕ) {B : ℝ}
    (hBound : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => averageKernelOscillation (periodicBandKernel n (W n))
      (sampledEnvelope b n)) atTop (nhds 0) := by
  let μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun n => unitGridStep n
    (kernelEnvelopeOscillation (periodicBandKernel n (W n)) (sampledEnvelope b n))
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (unitGridStep_measurable n _).aestronglyMeasurable
  have hNonneg (n : ℕ) (i : Fin (n + 1)) :=
    kernelEnvelopeOscillation_nonneg _ (periodicBandKernel_nonneg n (W n)) (sampledEnvelope b n) i
  have hOsc (n : ℕ) (i : Fin (n + 1)) :
      kernelEnvelopeOscillation (periodicBandKernel n (W n)) (sampledEnvelope b n) i ≤ 2 * B := by
    have hB : 0 ≤ B := (abs_nonneg (b 0)).trans (hBound 0 (by simp))
    calc
      _ ≤ ∑ j, periodicBandKernel n (W n) i j * (2 * B) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (periodicBandKernel_nonneg n (W n) i j)
        exact (abs_sub _ _).trans (by
          have hi := hBound _ (cycle_sample_point_bounds n i)
          have hj := hBound _ (cycle_sample_point_bounds n j)
          change |sampledEnvelope b n j| ≤ B at hj
          change |sampledEnvelope b n i| ≤ B at hi
          linarith)
      _ = (∑ j, periodicBandKernel n (W n) i j) * (2 * B) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (2 * B) := mul_le_mul_of_nonneg_right (periodicBandKernel_row_le_one n (W n) i) (by positivity)
      _ = 2 * B := one_mul _
  have hBnd (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ 2 * B := by
    change ‖kernelEnvelopeOscillation (periodicBandKernel n (W n)) (sampledEnvelope b n) (unitGridIndex n x)‖ ≤ 2 * B
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg n (unitGridIndex n x))]
    exact hOsc n _
  have hLimit : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (nhds (0 : ℝ)) := by
    have hNe : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [hCont, ae_restrict_mem measurableSet_Ico, hNe] with x hc hx hne
    exact band_oscillation_at_continuity b W hSub ⟨lt_of_le_of_ne hx.1 hne.symm, hx.2⟩ hc
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 2 * B) hMeas
    (integrable_const _) (fun n => Eventually.of_forall (hBnd n)) hLimit
  simpa only [F, μ, unitGridStep_integral, integral_zero, averageKernelOscillation,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hInt

end EllipticLaw.Section5
