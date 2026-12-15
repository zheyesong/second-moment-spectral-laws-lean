module

public import EllipticLaw.Section4.SmoothCompactLaplacian
public import EllipticLaw.Appendix.CompactTestIntegralBound

/-! # Disk Laplacian pairings converge against locally integrable functions -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem local_diskLaplacian_pairing_error (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (T : ℝ) (hSupp : tsupport φ ⊆ Metric.closedBall (0 : ℂ) T)
    (U : ℂ → ℝ) (hU : Measurable U) (hi : IntegrableOn U (Metric.closedBall (0 : ℂ) (T + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      Integrable (fun z => U z * Laplacian.laplacian φ z) volume ∧
      Integrable (fun z => U z * diskLaplacianApproximation R φ z) volume ∧
      |(∫ z : ℂ, U z * diskLaplacianApproximation R φ z) -
        ∫ z : ℂ, U z * Laplacian.laplacian φ z| ≤
          C * R * ∫ z in Metric.closedBall (0 : ℂ) (T + 1), |U z| := by
  obtain ⟨C, hC, hError⟩ := compact_smooth_diskLaplacian_error φ hφ hs
  obtain ⟨M, hM, hLapBound⟩ := compact_smooth_classical_laplacian_bound φ hφ hs
  have hLapMeas := (smooth_classical_laplacian_continuous φ hφ).measurable
  have hLapSupp (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) (T + 1)) :
      Laplacian.laplacian φ z = 0 := by
    apply laplacian_zero_outside_tsupport
    intro he
    exact hz (Metric.closedBall_subset_closedBall (by linarith : T ≤ T + 1) (hSupp he))
  have hPair0 := (compact_test_integral_bound (Laplacian.laplacian φ) U hLapMeas
    (T + 1) M hLapBound hLapSupp hi).1
  have hPair : Integrable (fun z => U z * Laplacian.laplacian φ z) volume := by
    simpa only [mul_comm] using hPair0
  refine ⟨C, hC, ?_⟩
  intro R hR hR1
  have hErrMeas := (diskLaplacianApproximation_measurable hR φ hφ.continuous.measurable).sub hLapMeas
  have hErrSupp (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) (T + 1)) :
      diskLaplacianApproximation R φ z - Laplacian.laplacian φ z = 0 := by
    obtain ⟨h1, h2⟩ := diskLaplacian_common_support φ T hSupp hR hR1 z hz
    rw [h1, h2, sub_self]
  have hErr := compact_test_integral_bound
    (fun z => diskLaplacianApproximation R φ z - Laplacian.laplacian φ z) U hErrMeas
    (T + 1) (C * R) (hError R hR) hErrSupp hi
  have hErrInt : Integrable (fun z => U z *
      (diskLaplacianApproximation R φ z - Laplacian.laplacian φ z)) volume := by
    simpa only [mul_comm] using hErr.1
  have hTotal : Integrable (fun z => U z * diskLaplacianApproximation R φ z) volume := by
    apply (hErrInt.add hPair).congr
    exact ae_of_all _ (fun z => by change U z * (_ - _) + U z * _ = U z * _; ring)
  refine ⟨hPair, hTotal, ?_⟩
  have hDiff := integral_sub hTotal hPair
  change (∫ z : ℂ, U z * diskLaplacianApproximation R φ z - U z * Laplacian.laplacian φ z) =
    (∫ z : ℂ, U z * diskLaplacianApproximation R φ z) -
      ∫ z : ℂ, U z * Laplacian.laplacian φ z at hDiff
  rw [← hDiff]
  have he : (∫ z : ℂ, U z * diskLaplacianApproximation R φ z - U z * Laplacian.laplacian φ z) =
      ∫ z : ℂ, (diskLaplacianApproximation R φ z - Laplacian.laplacian φ z) * U z := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by ring)
  rw [he]
  exact hErr.2

theorem locally_integrable_diskLaplacian_pairing_tendsto (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (U : ℂ → ℝ) (hU : Measurable U)
    (hi : ∀ T : ℝ, IntegrableOn U (Metric.closedBall (0 : ℂ) T))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hR1 : ∀ n, R n ≤ 1)
    (hZero : Tendsto R atTop (nhds 0)) :
    Tendsto (fun n => ∫ z : ℂ, U z * diskLaplacianApproximation (R n) φ z) atTop
      (nhds (∫ z : ℂ, U z * Laplacian.laplacian φ z)) := by
  obtain ⟨T, hSupp⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC, hh⟩ := local_diskLaplacian_pairing_error φ hφ hs T hSupp U hU (hi (T + 1))
  let I := ∫ z in Metric.closedBall (0 : ℂ) (T + 1), |U z|
  have hz : Tendsto (fun n => C * R n * I) atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using (hZero.const_mul C).mul_const I
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz.eventually (eventually_lt_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hh (R n) (hR n) (hR1 n)).2.2.trans_lt hn

end EllipticLaw.Section4
