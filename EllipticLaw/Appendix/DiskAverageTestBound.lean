module

public import EllipticLaw.Appendix.CompactTestIntegralBound
public import EllipticLaw.Appendix.DiskAverageLinearity

/-! # A compact test of the disk-averaging difference is controlled by local L1 -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_compact_test_bound {R : ℝ} (hR : 0 < R) (T M : ℝ) (hM : 0 ≤ M)
    (φ f : ℂ → ℝ) (hφ : Measurable φ) (hf : Measurable f)
    (hbound : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0)
    (hi : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) :
    Integrable (fun z => φ z * (diskAverage R f z - f z)) volume ∧
      |∫ z : ℂ, φ z * (diskAverage R f z - f z)| ≤
        M * ((∫ z in Metric.closedBall (0 : ℂ) (T + R), |f z|) +
          ∫ z in Metric.closedBall (0 : ℂ) T, |f z|) := by
  have hAv := diskAverage_local_L1_bound hR T f hf hi
  have hsmall : IntegrableOn f (Metric.closedBall (0 : ℂ) T) :=
    hi.mono_set (Metric.closedBall_subset_closedBall (by linarith))
  have hPa := compact_test_integral_bound φ (diskAverage R f) hφ T M hbound hsupp hAv.1
  have hPf := compact_test_integral_bound φ f hφ T M hbound hsupp hsmall
  have he : (fun z => φ z * (diskAverage R f z - f z)) =
      (fun z => φ z * diskAverage R f z - φ z * f z) := by
    funext z
    ring
  rw [he]
  refine ⟨hPa.1.sub hPf.1, ?_⟩
  rw [integral_sub hPa.1 hPf.1]
  calc
    _ ≤ |∫ z : ℂ, φ z * diskAverage R f z| + |∫ z : ℂ, φ z * f z| := abs_sub _ _
    _ ≤ M * (∫ z in Metric.closedBall (0 : ℂ) T, |diskAverage R f z|) +
        M * (∫ z in Metric.closedBall (0 : ℂ) T, |f z|) := add_le_add hPa.2 hPf.2
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hAv.2 hM
      linarith

end EllipticLaw
