module

public import EllipticLaw.Section5.SymmetricRegularizationLocalL1
public import EllipticLaw.Section4.PlanarLocalL1

/-! # Locally uniformly bounded pointwise limits converge in local L1 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem bounded_pointwise_limit_local_L1 (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ)
    (hf : ∀ n, Measurable (f n)) (hPoint : ∀ z, Tendsto (fun n => f n z) atTop (nhds (g z)))
    (hBound : ∀ R : ℝ, ∃ C : ℝ, ∀ n z, z ∈ Metric.closedBall (0 : ℂ) R → |f n z| ≤ C) :
    PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1 f g := by
  have hg : StronglyMeasurable g := stronglyMeasurable_of_tendsto atTop
    (fun n => (hf n).stronglyMeasurable) (tendsto_pi_nhds.mpr hPoint)
  have hDisk (R : ℝ) : IntegrableOn g (Metric.closedBall (0 : ℂ) R) ∧
      Tendsto (fun n => planarLocalDistance (f n) g R) atTop (nhds 0) := by
    let m := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) R)
    letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    obtain ⟨C, hC⟩ := hBound R
    have hgC : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |g z| ≤ C := by
      intro z hz
      exact le_of_tendsto' (hPoint z).abs (fun n => hC n z hz)
    have hgm : ∀ᵐ z ∂m, |g z| ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact hgC z hz
    have hgi : Integrable g m := (integrable_const C).mono' hg.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hgm)
    refine ⟨hgi, ?_⟩
    have hDom (n : ℕ) : ∀ᵐ z ∂m, ‖|f n z - g z|‖ ≤ 2 * C := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hC n z hz, hgC z hz])
    have hLim : ∀ᵐ z ∂m, Tendsto (fun n => |f n z - g z|) atTop (nhds (0 : ℝ)) := by
      exact Eventually.of_forall (fun z => by
        simpa only [sub_self, abs_zero] using ((hPoint z).sub_const (g z)).abs)
    have hInt := tendsto_integral_of_dominated_convergence (μ := m) (fun _ => 2 * C)
      (fun n => ((hf n).sub hg.measurable).abs.aestronglyMeasurable)
      (integrable_const _) hDom hLim
    simpa only [integral_zero, planarLocalDistance, m, Pi.sub_apply] using hInt
  exact ⟨fun R => (hDisk R).1, fun R => (hDisk R).2⟩

end EllipticLaw.Section5
