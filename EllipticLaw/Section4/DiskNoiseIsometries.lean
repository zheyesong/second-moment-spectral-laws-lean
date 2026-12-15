module

public import EllipticLaw.Section4.BoundedDiskNoise
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Symmetry of uniform disk noise and its first polynomial moments -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diskProbabilityMeasure_isometry (R : ℝ) (e : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving e (diskProbabilityMeasure R) (diskProbabilityMeasure R) := by
  have hp : e ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball 0 R := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have h := e.measurePreserving.restrict_preimage (measurableSet_ball (x := (0 : ℂ)) (ε := R))
  rw [hp] at h
  exact h.smul_measure _

theorem integral_disk_isometry (R : ℝ) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℝ)
    (hf : Measurable f) :
    (∫ z, f (e z) ∂diskProbabilityMeasure R) = ∫ z, f z ∂diskProbabilityMeasure R := by
  have h := integral_map e.continuous.measurable.aemeasurable hf.aestronglyMeasurable
    (μ := diskProbabilityMeasure R)
  rw [(diskProbabilityMeasure_isometry R e).map_eq] at h
  exact h.symm

theorem continuous_integrable_diskProbabilityMeasure {R : ℝ} (hR : 0 < R)
    (f : ℂ → ℝ) (hf : Continuous f) : Integrable f (diskProbabilityMeasure R) := by
  have hi : IntegrableOn f (Metric.ball (0 : ℂ) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      hf.continuousOn).mono_set Metric.ball_subset_closedBall
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))

theorem integral_disk_re (R : ℝ) : (∫ z : ℂ, z.re ∂diskProbabilityMeasure R) = 0 := by
  have h := integral_disk_isometry R (LinearIsometryEquiv.neg ℝ) (fun z => z.re) (by fun_prop)
  simp only [LinearIsometryEquiv.coe_neg, Complex.neg_re, integral_neg] at h
  linarith

theorem integral_disk_im (R : ℝ) : (∫ z : ℂ, z.im ∂diskProbabilityMeasure R) = 0 := by
  have h := integral_disk_isometry R (LinearIsometryEquiv.neg ℝ) (fun z => z.im) (by fun_prop)
  simp only [LinearIsometryEquiv.coe_neg, Complex.neg_im, integral_neg] at h
  linarith

theorem integral_disk_re_mul_im (R : ℝ) :
    (∫ z : ℂ, z.re * z.im ∂diskProbabilityMeasure R) = 0 := by
  have h := integral_disk_isometry R Complex.conjLIE (fun z => z.re * z.im) (by fun_prop)
  simp only [Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im, mul_neg, integral_neg] at h
  linarith

theorem integral_disk_re_sq_eq_im_sq (R : ℝ) :
    (∫ z : ℂ, z.re ^ 2 ∂diskProbabilityMeasure R) =
      ∫ z : ℂ, z.im ^ 2 ∂diskProbabilityMeasure R := by
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := _root_.rotation ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h := integral_disk_isometry R e (fun z => z.re ^ 2) (by fun_prop)
  have he (z : ℂ) : (e z).re ^ 2 = z.im ^ 2 := by
    simp [e, _root_.rotation_apply, Complex.mul_re]
  simp_rw [he] at h
  exact h.symm

end EllipticLaw.Section4
