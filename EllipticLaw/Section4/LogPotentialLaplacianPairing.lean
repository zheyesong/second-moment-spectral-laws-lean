module

public import EllipticLaw.Section4.DiskLaplacianPairing
public import EllipticLaw.Section4.DiskAverageDuality
public import EllipticLaw.Section4.DiskPotentialRecovery

/-! # The conventional weak Laplacian of a logarithmic potential is its measure -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem logPotential_classical_laplacian_pairing (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ z : ℂ, measureLogPotential ν z * Laplacian.laplacian φ z) =
      (2 * Real.pi) * ∫ z, φ z ∂ν := by
  let R := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  have hR1 (n : ℕ) : R n ≤ 1 := by
    dsimp only [R]
    apply (div_le_one (by positivity : 0 < (n + 1 : ℝ))).mpr
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hZero : Tendsto R atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U := measureLogPotential ν
  have hU : Measurable U := measureLogPotential_measurable ν
  have hiU (T : ℝ) : IntegrableOn U (Metric.closedBall (0 : ℂ) T) :=
    logmoment_measureLogPotential_local_integrable ν hLog T
  obtain ⟨K, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hφ (by simp)
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hs
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hBound (z : ℂ) : |φ z| ≤ M := by
    have hh : |φ z| ≤ B := by simpa only [Real.norm_eq_abs] using hB z
    exact hh.trans (le_max_left _ _)
  obtain ⟨T, hSupp⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
  have hSuppFun (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) T) : φ z = 0 := by
    by_contra hn
    exact hz (hSupp (subset_closure (show z ∈ Function.support φ from hn)))
  have hRecover := logmoment_potential_recovery_test ν hLog R hR hZero φ hLip hBound
  have hPair := locally_integrable_diskLaplacian_pairing_tendsto φ hφ hs U hU hiU R hR hR1 hZero
  have hScale (n : ℕ) : (4 / (Real.pi * R n ^ 2)) *
      (∫ z : ℂ, φ z * (diskAverage (R n) U z - U z)) =
      (1 / (2 * Real.pi)) * ∫ z : ℂ, U z * diskLaplacianApproximation (R n) φ z := by
    have hDual := diskAverage_difference_compact_test_duality (hR n) φ U
      hφ.continuous.measurable hU T M hM hBound hSuppFun (hiU (T + R n))
    rw [hDual]
    have hIntegral : (∫ z : ℂ, U z * diskLaplacianApproximation (R n) φ z) =
        (8 / R n ^ 2) * ∫ z : ℂ, U z * (diskAverage (R n) φ z - φ z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by unfold diskLaplacianApproximation; ring)
    rw [hIntegral]
    field_simp <;> ring
  have hRecover' : Tendsto (fun n => (1 / (2 * Real.pi)) *
      ∫ z : ℂ, U z * diskLaplacianApproximation (R n) φ z) atTop (nhds (∫ z, φ z ∂ν)) :=
    hRecover.congr' (Eventually.of_forall hScale)
  have hPair' := hPair.const_mul (1 / (2 * Real.pi))
  have he := tendsto_nhds_unique hRecover' hPair'
  field_simp at he
  change (∫ z : ℂ, U z * Laplacian.laplacian φ z) = _
  nlinarith

theorem logPotential_ae_classical_laplacian_pairing (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (p : ℂ → ℝ) (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ z : ℂ, p z * Laplacian.laplacian φ z) = (2 * Real.pi) * ∫ z, φ z ∂ν := by
  calc
    _ = ∫ z : ℂ, measureLogPotential ν z * Laplacian.laplacian φ z := by
      apply integral_congr_ae
      filter_upwards [hp] with z hz
      rw [hz]
    _ = _ := logPotential_classical_laplacian_pairing ν hLog φ hφ hs

end EllipticLaw.Section4
