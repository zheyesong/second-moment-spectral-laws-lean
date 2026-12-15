module

public import EllipticLaw.Appendix.MatchingRootPotentialConvergence

/-! # Continuity off a compact real support without any density assumption -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem compact_real_logPotential_continuousAt (μ : Measure ℝ) [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) (hSupport : ∀ᵐ x ∂μ, |x| ≤ L) (z : ℂ)
    (hne : ∀ x ∈ Set.Icc (-L) L, z-(x:ℂ) ≠ 0) :
    ContinuousAt (fun w : ℂ => ∫ x : ℝ, Real.log ‖w-(x:ℂ)‖ ∂μ) z := by
  obtain ⟨x0,hx0,hMin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (-L) L).Nonempty from ⟨0,by constructor <;> linarith⟩)
    ((continuous_const.sub Complex.continuous_ofReal).norm.continuousOn :
      ContinuousOn (fun x : ℝ => ‖z-(x:ℂ)‖) (Set.Icc (-L) L))
  let δ := ‖z-(x0:ℂ)‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hne x0 hx0)
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (by linarith)
  let M := ‖z‖+1+L+|Real.log (δ/2)|
  have hBound : ∀ᶠ w in nhds z, ∀ᵐ (x : ℝ) ∂μ, ‖Real.log ‖w-(x:ℂ)‖‖ ≤ M := by
    filter_upwards [Metric.ball_mem_nhds z hη] with w hw
    filter_upwards [hSupport] with x hx
    have hxI : x ∈ Set.Icc (-L) L := abs_le.mp hx
    have hMinX : δ ≤ ‖z-(x:ℂ)‖ := hMin hxI
    have hwη : ‖w-z‖ < η := by simpa only [Metric.mem_ball,dist_eq_norm] using hw
    have hw1 : ‖w-z‖ ≤ 1 := hwη.le.trans (min_le_left _ _)
    have hwδ : ‖w-z‖ ≤ δ/2 := hwη.le.trans (min_le_right _ _)
    have hRev := norm_sub_norm_le (z-(x:ℂ)) (w-(x:ℂ))
    have hDiff : (z-(x:ℂ))-(w-(x:ℂ)) = z-w := by ring
    rw [hDiff,norm_sub_rev z w] at hRev
    have hLow : δ/2 ≤ ‖w-(x:ℂ)‖ := by linarith
    have hPos : 0 < ‖w-(x:ℂ)‖ := (by linarith : 0 < δ/2).trans_le hLow
    have hwNorm := norm_add_le (w-z) z
    rw [sub_add_cancel] at hwNorm
    have hUpper : ‖w-(x:ℂ)‖ ≤ ‖z‖+1+L := by
      have hh := norm_sub_le w (x:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at hh
      linarith
    have hLogLow := Real.log_le_log (by linarith : 0 < δ/2) hLow
    have hLogUpper := (Real.log_le_self (norm_nonneg (w-(x:ℂ)))).trans hUpper
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · dsimp [M]
      linarith [neg_abs_le (Real.log (δ/2)),norm_nonneg z]
    · dsimp [M]
      linarith [abs_nonneg (Real.log (δ/2))]
  apply continuousAt_of_dominated
    (Eventually.of_forall (fun w => (by fun_prop : Measurable (fun x : ℝ => Real.log ‖w-(x:ℂ)‖)).aestronglyMeasurable))
    hBound (integrable_const M)
  filter_upwards [hSupport] with x hx
  apply ContinuousAt.log
  · fun_prop
  · exact norm_ne_zero_iff.mpr (hne x (abs_le.mp hx))

theorem semicirclePotential_continuousAt {b : ℝ} (hb : 0 ≤ b) {z : ℂ}
    (hz : z ∉ focalSegment b) : ContinuousAt (semicirclePotential b) z := by
  apply compact_real_logPotential_continuousAt (semicircleMeasure b) (semicircleScale_nonneg b)
    (ae_semicircleMeasure_abs_le b) z
  intro x hx he
  apply hz
  rw [sub_eq_zero.mp he]
  exact ⟨rfl,hx.1,hx.2⟩

end EllipticLaw
