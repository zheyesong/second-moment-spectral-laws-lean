module

public import EllipticLaw.Section5.BandOscillationAtContinuity

/-! # All labels in a vanishing band window approach an interior continuity value -/

@[expose] public section
noncomputable section
open Filter Set
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem band_sample_values_near_continuity (b : ℝ → ℝ) (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hb : ContinuousAt b x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : Fin (n + 1), cyclicStepDistance n (j - unitGridIndex n x) ≤ W n →
      |sampledEnvelope b n j - b x| < ε := by
  have hGrid := unitGridPoint_tendsto (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
  have hGap := (hGrid.sub_const x).abs
  simp only [sub_self, abs_zero] at hGap
  have hTotal := hSub.add hGap
  simp only [add_zero] at hTotal
  have hLow := hGrid.sub hSub
  simp only [sub_zero] at hLow
  have hUp := hGrid.add hSub
  simp only [add_zero] at hUp
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hb ε hε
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
  intro j hBand
  have hLocal := cyclic_band_normalized_local i j hLower hUpper hBand
  have hTri := abs_sub_le (j.val / (n + 1 : ℝ)) (i.val / (n + 1 : ℝ)) x
  have hDist : dist (j.val / (n + 1 : ℝ)) x < δ := by
    rw [Real.dist_eq]
    change (W n : ℝ) / (n + 1 : ℝ) + |i.val / (n + 1 : ℝ) - x| < δ at hnTotal
    linarith
  exact hNear hDist

end EllipticLaw.Section5
