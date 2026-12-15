module

public import EllipticLaw.Basic

/-! # Compactly supported test pairings are controlled by a local L1 norm -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem compact_test_integral_bound (φ f : ℂ → ℝ) (hφ : Measurable φ) (T M : ℝ)
    (hbound : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0)
    (hf : IntegrableOn f (Metric.closedBall (0 : ℂ) T)) :
    Integrable (fun z => φ z * f z) volume ∧
      |∫ z : ℂ, φ z * f z| ≤ M * ∫ z in Metric.closedBall (0 : ℂ) T, |f z| := by
  have hloc : IntegrableOn (fun z => φ z * f z) (Metric.closedBall (0 : ℂ) T) :=
    hf.bdd_mul hφ.aestronglyMeasurable
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using! hbound z))
  have he : (Metric.closedBall (0 : ℂ) T).indicator (fun z => φ z * f z) = (fun z => φ z * f z) := by
    funext z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) T
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hsupp z hz, zero_mul]
  have hi := (integrable_indicator_iff measurableSet_closedBall).mpr hloc
  rw [he] at hi
  refine ⟨hi, ?_⟩
  calc
    _ = |∫ z in Metric.closedBall (0 : ℂ) T, φ z * f z| := by
      rw [← integral_indicator measurableSet_closedBall, he]
    _ ≤ ∫ z in Metric.closedBall (0 : ℂ) T, |φ z * f z| := by
      simpa only [Real.norm_eq_abs] using! norm_integral_le_integral_norm (fun z => φ z * f z)
        (μ := volume.restrict (Metric.closedBall (0 : ℂ) T))
    _ ≤ ∫ z in Metric.closedBall (0 : ℂ) T, M * |f z| := by
      apply integral_mono hloc.abs (hf.abs.const_mul M)
      intro z
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound z) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

end EllipticLaw
