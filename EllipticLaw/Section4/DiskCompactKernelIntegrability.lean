module

public import EllipticLaw.Section4.DiskNoiseIsometries
public import EllipticLaw.Appendix.DiskAverageTestBound
public import Mathlib.MeasureTheory.Group.Prod

/-! # Fubini integrability for a compact test against a locally integrable translate -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem compact_disk_translate_kernel_integrable {R : ℝ} (hR : 0 < R)
    (φ f : ℂ → ℝ) (hφ : Measurable φ) (hf : Measurable f) (T M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0)
    (hi : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) :
    Integrable (fun p : ℂ × ℂ => φ p.2 * f (p.2 + p.1))
      ((diskProbabilityMeasure R).prod (volume : Measure ℂ)) := by
  let μ := diskProbabilityMeasure R
  letI : IsProbabilityMeasure μ := diskProbabilityMeasure_probability hR
  let I := ∫ z in Metric.closedBall (0 : ℂ) (T + R), |f z|
  have hK : Measurable (fun p : ℂ × ℂ => φ p.2 * f (p.2 + p.1)) :=
    (hφ.comp measurable_snd).mul (hf.comp (measurable_snd.add measurable_fst))
  have hFib : ∀ᵐ h ∂μ,
      Integrable (fun z : ℂ => |φ z * f (z + h)|) volume ∧
        (∫ z : ℂ, |φ z * f (z + h)|) ≤ M * I := by
    filter_upwards [diskProbabilityMeasure_norm_bound R] with h hh
    obtain ⟨hLoc, hLocBound⟩ := local_translate_integral_bound f T R hi h hh
    have hTest := compact_test_integral_bound (fun z => |φ z|) (fun z => |f (z + h)|)
      hφ.abs T M (by intro z; simpa only [abs_abs] using hbound z)
      (by intro z hz; rw [hsupp z hz, abs_zero]) hLoc.abs
    have hInt : Integrable (fun z : ℂ => |φ z * f (z + h)|) volume := by
      simpa only [abs_mul] using hTest.1
    refine ⟨hInt, ?_⟩
    have hTestBound : (∫ z : ℂ, |φ z * f (z + h)|) ≤
        M * ∫ z in Metric.closedBall (0 : ℂ) T, |f (z + h)| := by
      have hn : 0 ≤ ∫ z : ℂ, |φ z| * |f (z + h)| :=
        integral_nonneg (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      simpa only [abs_abs, abs_of_nonneg hn, abs_mul] using hTest.2
    exact hTestBound.trans (mul_le_mul_of_nonneg_left hLocBound hM)
  have hAbs := integrable_nonnegative_prod_of_integrable_fiber_bound μ (volume : Measure ℂ)
    hK.abs (fun _ => abs_nonneg _) (fun _ => M * I) (integrable_const _) hFib
  exact (integrable_norm_iff hK.aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using hAbs.1)

theorem compact_disk_shifted_test_kernel_integrable {R : ℝ} (hR : 0 < R)
    (φ f : ℂ → ℝ) (hφ : Measurable φ) (hf : Measurable f) (T M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0)
    (hi : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) :
    Integrable (fun p : ℂ × ℂ => f p.2 * φ (p.2 - p.1))
      ((diskProbabilityMeasure R).prod (volume : Measure ℂ)) := by
  letI : IsProbabilityMeasure (diskProbabilityMeasure R) := diskProbabilityMeasure_probability hR
  have hK := compact_disk_translate_kernel_integrable hR φ f hφ hf T M hM hbound hsupp hi
  have hComp := (measurePreserving_prod_sub (diskProbabilityMeasure R) (volume : Measure ℂ)).integrable_comp_of_integrable hK
  apply hComp.congr
  exact ae_of_all _ (fun p => by simp only [Function.comp_apply, sub_add_cancel]; ring)

end EllipticLaw.Section4
