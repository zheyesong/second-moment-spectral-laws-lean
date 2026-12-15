module

public import EllipticLaw.Appendix.LocalTranslationIntegral
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # Disk averaging is bounded on local L1 with an enlarged disk -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_local_L1_bound {R : ℝ} (hR : 0 < R) (T : ℝ) (f : ℂ → ℝ)
    (hm : Measurable f) (hi : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) :
    IntegrableOn (diskAverage R f) (Metric.closedBall (0 : ℂ) T) ∧
      (∫ z in Metric.closedBall (0 : ℂ) T, |diskAverage R f z|) ≤
        ∫ z in Metric.closedBall (0 : ℂ) (T + R), |f z| := by
  let μ := diskProbabilityMeasure R
  let : IsProbabilityMeasure μ := diskProbabilityMeasure_probability hR
  let ν := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let I := ∫ z in Metric.closedBall (0 : ℂ) (T + R), |f z|
  have hF : Measurable (fun p : ℂ × ℂ => f (p.2 + p.1)) := hm.comp (measurable_snd.add measurable_fst)
  have hfib : ∀ᵐ v ∂μ, Integrable (fun z : ℂ => |f (z + v)|) ν ∧
      (∫ z, |f (z + v)| ∂ν) ≤ I := by
    filter_upwards [ae_diskProbabilityMeasure_mem_ball R] with v hv
    have hvn : ‖v‖ ≤ R := (by simpa only [Metric.mem_ball, dist_zero_right] using! hv : ‖v‖ < R).le
    have hh := local_translate_integral_bound f T R hi v hvn
    exact ⟨hh.1.abs, hh.2⟩
  have hAbs := integrable_nonnegative_prod_of_integrable_fiber_bound μ ν hF.abs
    (fun _ => abs_nonneg _) (fun _ => I) (integrable_const _) hfib
  have hFi : Integrable (fun p : ℂ × ℂ => f (p.2 + p.1)) (μ.prod ν) :=
    (integrable_norm_iff hF.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using! hAbs.1)
  have he (z : ℂ) : diskAverage R f z = ∫ v, f (z + v) ∂μ :=
    diskAverage_eq_integral_diskProbabilityMeasure hR f z
  have hAv : Integrable (fun z => ∫ v, f (z + v) ∂μ) ν := hFi.integral_prod_right
  refine ⟨?_, ?_⟩
  · change Integrable (fun z => diskAverage R f z) ν
    simp_rw [he]
    exact hAv
  · simp_rw [he]
    calc
      _ ≤ ∫ z, (∫ v, |f (z + v)| ∂μ) ∂ν := by
        apply integral_mono hAv.abs hAbs.1.integral_prod_right
        intro z
        simpa only [Real.norm_eq_abs] using! norm_integral_le_integral_norm (fun v => f (z + v)) (μ := μ)
      _ = ∫ p, |f (p.2 + p.1)| ∂μ.prod ν := (integral_prod_symm _ hAbs.1).symm
      _ ≤ I := by simpa only [integral_const, probReal_univ, one_smul] using! hAbs.2

end EllipticLaw
