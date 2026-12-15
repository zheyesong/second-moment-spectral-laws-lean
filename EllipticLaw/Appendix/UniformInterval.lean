module

public import EllipticLaw.Appendix.RedrawCoupling

/-! # Appendix A.5: the exact first and second moments of a centered uniform interval -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

def uniformInterval (R : ℝ) : Measure ℝ := cond volume (Set.Icc (-R) R)

theorem uniformInterval_probability {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (uniformInterval R) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem uniformInterval_ae_abs_le (R : ℝ) : ∀ᵐ x ∂uniformInterval R, |x| ≤ R :=
  (ae_cond_mem measurableSet_Icc).mono (fun _ hx => abs_le.mpr hx)

theorem uniformInterval_memLp {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) :
    MemLp (fun x : ℝ => x) p (uniformInterval R) := by
  have := uniformInterval_probability hR
  exact MemLp.of_bound aestronglyMeasurable_id R (uniformInterval_ae_abs_le R)

theorem uniformInterval_first_moment {R : ℝ} (hR : 0 < R) :
    (∫ x : ℝ, x ∂uniformInterval R) = 0 := by
  rw [uniformInterval, integral_cond]
  have he : (∫ x : ℝ in Set.Icc (-R) R, x) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have h := integral_pow (a := -R) (b := R) (n := 1)
    simp only [pow_one] at h
    rw [h]
    ring
  rw [he, mul_zero]

theorem uniformInterval_second_moment {R : ℝ} (hR : 0 < R) :
    (∫ x : ℝ, x ^ 2 ∂uniformInterval R) = R ^ 2 / 3 := by
  rw [uniformInterval, integral_cond]
  have he : (∫ x : ℝ in Set.Icc (-R) R, x ^ 2) = (R ^ 3 - (-R) ^ 3) / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
    norm_num
  rw [he]
  simp only [Measure.real, Real.volume_Icc, sub_neg_eq_add]
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ R + R)]
  field_simp
  ring

end EllipticLaw
