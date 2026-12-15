module

public import EllipticLaw.Section5.BandDiagonalBrownReduction
public import EllipticLaw.Section5.EnvelopeCircularMixture
public import EllipticLaw.Section5.WeakRadialNecessity

/-! # The actual Brown measures of weighted periodic bands converge to the circular mixture -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem weighted_band_brown_weak_limit (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => fockBrownMeasure (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_nonneg b hb n (W n)) (fun _ => 0)) atTop
      (nhds (envelopeCircularMixture b)) := by
  let μ : ℕ → ProbabilityMeasure ℂ := fun n => fockBrownMeasure (weightedPeriodicBandProfile b n (W n))
    (weightedPeriodicBandProfile_nonneg b hb n (W n)) (fun _ => 0)
  let δ : ℕ → ProbabilityMeasure ℂ := fun n => diagonalCircularMixture (sampledEnvelope b n)
  let ν := envelopeCircularMixture b
  have hWeakδ : Tendsto δ atTop (nhds ν) :=
    sampled_circular_mixtures_tendsto b hb (fun x _ => by rw [abs_of_nonneg (hb x)]; exact hbB x) hCont
  have hBoundδ (n : ℕ) : ∀ᵐ w ∂(δ n : Measure ℂ), ‖w‖ ≤ B :=
    diagonalCircularMixture_ae_norm_le _ (fun i => hb _) (fun i => hbB _)
  have hBoundν := weak_limit_common_norm_bound δ ν hWeakδ hBoundδ
  have hLogδ (n : ℕ) := compact_log_norm_square_integrable (δ n : Measure ℂ) (hBoundδ n)
  have hLogν := compact_log_norm_square_integrable (ν : Measure ℂ) hBoundν
  have hLocalδ (R : ℝ) := weak_localPotentialDistance_tendsto_of_log_tails δ ν hWeakδ hLogδ hLogν
    (uniform_log_tails_of_common_norm_bound δ hBoundδ) R
  have hLogμ (n : ℕ) := fockBrownMeasure_logMoment (weightedPeriodicBandProfile b n (W n))
    (weightedPeriodicBandProfile_nonneg b hb n (W n)) (fun _ => 0)
  have hBoundμ (n : ℕ) : ∀ᵐ w ∂(μ n : Measure ℂ), ‖w‖ ≤ Real.sqrt (B ^ 2 + 1) := by
    apply fockBrown_ae_norm_le_sqrt_of_row_bound _ _ (by positivity : 0 < B ^ 2 + 1)
    intro i
    exact (weightedPeriodicBandProfile_row_bound b hb hB hbB n (W n) i).trans (by linarith)
  apply (weak_iff_localPotentialDistance_of_logarithmic_tails μ ν hLogμ hLogν
    (uniform_log_tails_of_common_norm_bound μ hBoundμ)).mpr
  have hDiff (R : ℝ) : Tendsto (fun n => planarLocalDistance
      (measureLogPotential (μ n)) (measureLogPotential (δ n)) R) atTop (nhds 0) := by
    have h := band_diagonal_brown_potential_difference b hb hB hbB hCont W hSub R
    have hEq (n : ℕ) : fockBrownMeasure ((diagonalEnvelopeSequence (sampledEnvelope b)).S n)
        ((diagonalEnvelopeSequence (sampledEnvelope b)).nonneg n) (fun _ => 0) = δ n :=
      diagonal_fockBrown_eq_circular_mixture (sampledEnvelope b n) (fun i => hb _) (fun i => hbB _)
    simpa only [hEq, μ] using h
  exact tendstoPlanarLocalL1_of_triangle
    (fun n => measureLogPotential (μ n)) (fun n => measureLogPotential (δ n)) (measureLogPotential ν)
    (fun n => logmoment_measureLogPotential_local_integrable _ (hLogμ n))
    (fun n => logmoment_measureLogPotential_local_integrable _ (hLogδ n))
    (logmoment_measureLogPotential_local_integrable _ hLogν) hDiff hLocalδ

end EllipticLaw.Section5
