module

public import EllipticLaw.Section5.CyclicBandLocality
public import EllipticLaw.Section5.AlmostEverywhereGridQuadrature
public import EllipticLaw.Section5.ContinuousBandOscillation

/-! # Band oscillation vanishes at every interior continuity point of the envelope -/

@[expose] public section
noncomputable section
open Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem band_oscillation_at_continuity (b : ℝ → ℝ) (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hb : ContinuousAt b x) :
    Tendsto (fun n => kernelEnvelopeOscillation (periodicBandKernel n (W n))
      (sampledEnvelope b n) (unitGridIndex n x)) atTop (nhds 0) := by
  have hGrid := unitGridPoint_tendsto (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
  have hGap := (hGrid.sub_const x).abs
  simp only [sub_self, abs_zero] at hGap
  have hTotal := hSub.add hGap
  simp only [add_zero] at hTotal
  have hLow := hGrid.sub hSub
  simp only [sub_zero] at hLow
  have hUp := hGrid.add hSub
  simp only [add_zero] at hUp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hb (ε / 4) (by positivity)
  filter_upwards [hLow.eventually (eventually_gt_nhds hx.1),
    hUp.eventually (eventually_lt_nhds hx.2),
    hTotal.eventually (eventually_lt_nhds hδ), hGap.eventually (eventually_lt_nhds hδ)] with n hnLo hnUp hnTotal hnGap
  let i := unitGridIndex n x
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hLower : W n < i.val := by
    have hR : (W n : ℝ) / (n + 1 : ℝ) < i.val / (n + 1 : ℝ) := sub_pos.mp hnLo
    have h := (div_lt_div_iff_of_pos_right hN).mp hR
    exact_mod_cast h
  have hUpper : i.val + W n < n + 1 := by
    have hR : ((i.val : ℝ) + W n) / (n + 1 : ℝ) < 1 := by rw [add_div]; exact hnUp
    have h := (div_lt_one hN).mp hR
    exact_mod_cast h
  have hRoot : |sampledEnvelope b n i - b x| < ε / 4 := by
    have h := hNear (by simpa only [Real.dist_eq] using hnGap)
    simpa only [Real.dist_eq, sampledEnvelope] using h
  have hNeighbor (j : Fin (n + 1)) (hBand : cyclicStepDistance n (j - i) ≤ W n) :
      |sampledEnvelope b n j - sampledEnvelope b n i| < ε / 2 := by
    have hLocal := cyclic_band_normalized_local i j hLower hUpper hBand
    have hTri := abs_sub_le (j.val / (n + 1 : ℝ)) (i.val / (n + 1 : ℝ)) x
    have hDist : dist (j.val / (n + 1 : ℝ)) x < δ := by
      rw [Real.dist_eq]
      change (W n : ℝ) / (n + 1 : ℝ) + |i.val / (n + 1 : ℝ) - x| < δ at hnTotal
      linarith
    have hJ := hNear hDist
    rw [Real.dist_eq] at hJ
    have hB := abs_sub_le (sampledEnvelope b n j) (b x) (sampledEnvelope b n i)
    change |sampledEnvelope b n j - b x| < ε / 4 at hJ
    rw [abs_sub_comm (b x) (sampledEnvelope b n i)] at hB
    linarith
  have hOsc : kernelEnvelopeOscillation (periodicBandKernel n (W n)) (sampledEnvelope b n) i ≤ ε / 2 := by
    calc
      _ ≤ ∑ j, periodicBandKernel n (W n) i j * (ε / 2) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hMem : j - i ∈ periodicBandSupport n (W n + 1)
        · exact mul_le_mul_of_nonneg_left
            (hNeighbor j ((periodicBandSupport_distance_all n (W n) (j - i)).mp hMem)).le
            (periodicBandKernel_nonneg n (W n) i j)
        · simp [periodicBandKernel, hMem]
      _ = (∑ j, periodicBandKernel n (W n) i j) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right (periodicBandKernel_row_le_one n (W n) i) (by positivity)
      _ = ε / 2 := one_mul _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (kernelEnvelopeOscillation_nonneg _ (periodicBandKernel_nonneg n (W n)) _ _)]
  linarith

end EllipticLaw.Section5
