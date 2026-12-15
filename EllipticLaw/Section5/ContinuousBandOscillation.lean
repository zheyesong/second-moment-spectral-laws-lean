module

public import EllipticLaw.Section5.PeriodicEnvelopeSampling
public import EllipticLaw.Section5.KernelEnvelopeOscillation
public import EllipticLaw.Section5.WeightedKernelSequenceReduction

/-! # Continuous periodic envelopes have vanishing mean band oscillation -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem averageKernelOscillation_le_of_local_bound {ι : Type*} [Fintype ι]
    (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j) (hRows : ∀ i, (∑ j, K i j) ≤ 1)
    (b : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hNear : ∀ i j, K i j ≠ 0 → |b j - b i| ≤ δ) :
    averageKernelOscillation K b ≤ δ := by
  have hRow (i : ι) : kernelEnvelopeOscillation K b i ≤ δ := by
    calc
      _ ≤ ∑ j, K i j * δ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hZero : K i j = 0
        · simp [hZero]
        · exact mul_le_mul_of_nonneg_left (hNear i j hZero) (hK i j)
      _ = (∑ j, K i j) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (hRows i) hδ
      _ = δ := one_mul _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hRow i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans
  by_cases hEmpty : Fintype.card ι = 0
  · simpa only [hEmpty, Nat.cast_zero, mul_zero, zero_mul, div_zero] using hδ
  · have hCard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEmpty
    exact le_of_eq (mul_div_cancel_left₀ _ hCard)

theorem continuous_periodic_band_oscillation_tendsto (b : ℝ → ℝ) (hContinuous : Continuous b)
    (hPeriodic : Function.Periodic b 1) (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => averageKernelOscillation (periodicBandKernel n (W n)) (sampledEnvelope b n))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [continuous_periodic_band_envelope_near b hContinuous hPeriodic W hSub
    (show 0 < ε / 2 by positivity)] with n hn
  have hBound : averageKernelOscillation (periodicBandKernel n (W n)) (sampledEnvelope b n) ≤ ε / 2 := by
    apply averageKernelOscillation_le_of_local_bound _ (periodicBandKernel_nonneg n (W n))
      (periodicBandKernel_row_le_one n (W n)) _ (by positivity)
    intro i j hNonzero
    have hMem : j - i ∈ periodicBandSupport n (W n + 1) := by
      by_contra hNot
      exact hNonzero (by simp only [periodicBandKernel, if_neg hNot])
    exact (hn i j ((periodicBandSupport_distance_all n (W n) (j - i)).mp hMem)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (averageKernelOscillation_nonneg _ (periodicBandKernel_nonneg n (W n)) _)]
  linarith

def rawPeriodicBandSequence (W : ℕ → ℕ) : GeneralProfileSequence where
  S n := periodicBandKernel n (W n)
  nonneg n := periodicBandKernel_nonneg n (W n)

theorem continuous_band_tree_coefficients_reduce_to_diagonal
    (b : ℝ → ℝ) (hContinuous : Continuous b) (hPeriodic : Function.Periodic b 1)
    (hb : ∀ x, 0 ≤ b x) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    (t : MarkedPlaneTree) :
    Tendsto (fun n => markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 0) -
      markedPlaneWeight t ((diagonalEnvelopeSequence (sampledEnvelope b)).S n) (fun _ => 0))
      atTop (nhds 0) := by
  exact weighted_tree_coefficients_reduce_to_diagonal (rawPeriodicBandSequence W)
    (fun n => periodicBandKernel_symmetric n (W n))
    (periodicBandKernel_eventually_stochastic W hSub) (sampledEnvelope b)
    (fun n i => hb _) hB (fun n i => hbB _)
    (continuous_periodic_band_oscillation_tendsto b hContinuous hPeriodic W hSub) t

end EllipticLaw.Section5
