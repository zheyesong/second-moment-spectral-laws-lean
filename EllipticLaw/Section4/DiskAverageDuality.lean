module

public import EllipticLaw.Section4.DiskCompactKernelIntegrability

/-! # Symmetric disk averaging is self-adjoint against compact tests -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem integral_disk_sub_eq_average {R : ℝ} (hR : 0 < R) (φ : ℂ → ℝ)
    (hφ : Measurable φ) (w : ℂ) :
    (∫ h, φ (w - h) ∂diskProbabilityMeasure R) = diskAverage R φ w := by
  calc
    _ = ∫ h, φ (w + (LinearIsometryEquiv.neg ℝ : ℂ ≃ₗᵢ[ℝ] ℂ) h)
        ∂diskProbabilityMeasure R := by
      congr 1
    _ = ∫ h, φ (w + h) ∂diskProbabilityMeasure R :=
      integral_disk_isometry R (LinearIsometryEquiv.neg ℝ) (fun h => φ (w + h))
        (hφ.comp (measurable_const.add measurable_id))
    _ = _ := (diskAverage_eq_integral_diskProbabilityMeasure hR φ w).symm

theorem diskAverage_compact_test_duality {R : ℝ} (hR : 0 < R)
    (φ f : ℂ → ℝ) (hφ : Measurable φ) (hf : Measurable f) (T M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0)
    (hi : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) :
    Integrable (fun z => φ z * diskAverage R f z) volume ∧
      Integrable (fun z => f z * diskAverage R φ z) volume ∧
      (∫ z : ℂ, φ z * diskAverage R f z) = ∫ z : ℂ, f z * diskAverage R φ z := by
  let μ := diskProbabilityMeasure R
  letI : IsProbabilityMeasure μ := diskProbabilityMeasure_probability hR
  let K := fun p : ℂ × ℂ => φ p.2 * f (p.2 + p.1)
  let L := fun p : ℂ × ℂ => f p.2 * φ (p.2 - p.1)
  have hK : Integrable K (μ.prod (volume : Measure ℂ)) :=
    compact_disk_translate_kernel_integrable hR φ f hφ hf T M hM hbound hsupp hi
  have hL : Integrable L (μ.prod (volume : Measure ℂ)) :=
    compact_disk_shifted_test_kernel_integrable hR φ f hφ hf T M hM hbound hsupp hi
  have heL (z : ℂ) : φ z * diskAverage R f z = ∫ h, K (h, z) ∂μ := by
    change φ z * diskAverage R f z = ∫ h, φ z * f (z + h) ∂diskProbabilityMeasure R
    rw [integral_const_mul, diskAverage_eq_integral_diskProbabilityMeasure hR]
  have heR (z : ℂ) : f z * diskAverage R φ z = ∫ h, L (h, z) ∂μ := by
    change f z * diskAverage R φ z = ∫ h, f z * φ (z - h) ∂diskProbabilityMeasure R
    rw [integral_const_mul, integral_disk_sub_eq_average hR φ hφ]
  refine ⟨hK.integral_prod_right.congr (ae_of_all _ (fun z => (heL z).symm)),
    hL.integral_prod_right.congr (ae_of_all _ (fun z => (heR z).symm)), ?_⟩
  have hmK : Measurable K :=
    (hφ.comp measurable_snd).mul (hf.comp (measurable_snd.add measurable_fst))
  have hShear := measurePreserving_prod_sub μ (volume : Measure ℂ)
  have hMap := integral_comp_measurePreserving hShear hmK.aestronglyMeasurable
  have hEq : (∫ p, K p ∂μ.prod (volume : Measure ℂ)) = ∫ p, L p ∂μ.prod (volume : Measure ℂ) := by
    rw [← hMap]
    apply integral_congr_ae
    exact ae_of_all _ (fun p => by simp only [K, L, sub_add_cancel]; ring)
  calc
    _ = ∫ z : ℂ, ∫ h, K (h, z) ∂μ := integral_congr_ae (ae_of_all _ heL)
    _ = ∫ p, K p ∂μ.prod (volume : Measure ℂ) := (integral_prod_symm K hK).symm
    _ = ∫ p, L p ∂μ.prod (volume : Measure ℂ) := hEq
    _ = ∫ z : ℂ, ∫ h, L (h, z) ∂μ := integral_prod_symm L hL
    _ = _ := integral_congr_ae (ae_of_all _ (fun z => (heR z).symm))

theorem diskAverage_difference_compact_test_duality {R : ℝ} (hR : 0 < R)
    (φ f : ℂ → ℝ) (hφ : Measurable φ) (hf : Measurable f) (T M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z, |φ z| ≤ M) (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → φ z = 0)
    (hi : IntegrableOn f (Metric.closedBall (0 : ℂ) (T + R))) :
    (∫ z : ℂ, φ z * (diskAverage R f z - f z)) =
      ∫ z : ℂ, f z * (diskAverage R φ z - φ z) := by
  obtain ⟨hLeft, hRight, hEq⟩ := diskAverage_compact_test_duality hR φ f hφ hf T M hM hbound hsupp hi
  have hSmall := hi.mono_set (Metric.closedBall_subset_closedBall (by linarith : T ≤ T + R))
  have hPair := (compact_test_integral_bound φ f hφ T M hbound hsupp hSmall).1
  have hPair' : Integrable (fun z => f z * φ z) volume := by simpa only [mul_comm] using hPair
  have h1 := integral_sub hLeft hPair
  have h2 := integral_sub hRight hPair'
  change (∫ z : ℂ, φ z * diskAverage R f z - φ z * f z) =
    (∫ z : ℂ, φ z * diskAverage R f z) - ∫ z : ℂ, φ z * f z at h1
  change (∫ z : ℂ, f z * diskAverage R φ z - f z * φ z) =
    (∫ z : ℂ, f z * diskAverage R φ z) - ∫ z : ℂ, f z * φ z at h2
  simp only [mul_sub]
  rw [h1, h2, hEq]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun z => mul_comm _ _)

end EllipticLaw.Section4
