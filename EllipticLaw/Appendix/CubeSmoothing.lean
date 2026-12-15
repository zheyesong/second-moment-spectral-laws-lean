module

public import EllipticLaw.Appendix.SmoothingParameters
public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.5: cube smoothing gives positive density on the entire cube -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def cubeSmoothing (μ : Measure (Coordinates d)) (R : ℝ) (p : ℝ≥0) : Measure (Coordinates d) :=
  lawMixture μ (uniformCube d R) p

theorem cubeSmoothing_probability (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 < R) (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (cubeSmoothing μ R p) := by
  have := uniformCube_probability d hR
  exact lawMixture_probability μ (uniformCube d R) p hp

theorem cubeSmoothing_centered (μ : Measure (Coordinates d))
    {R : ℝ} (hR : 0 < R) (p : ℝ≥0)
    (hμ : Integrable (fun x : Coordinates d => x) μ) (hmμ : (∫ x : Coordinates d, x ∂μ) = 0) :
    (∫ x : Coordinates d, x ∂cubeSmoothing μ R p) = 0 := by
  have := uniformCube_probability d hR
  exact lawMixture_centered μ (uniformCube d R) p hμ ((uniformCube_memLp d hR).integrable (by norm_num))
    hmμ (uniformCube_centered d R)

theorem cubeSmoothing_ae_mem (μ : Measure (Coordinates d)) (R : ℝ) (p : ℝ≥0)
    (hμ : ∀ᵐ x ∂μ, x ∈ coordinateCube d R) :
    ∀ᵐ x ∂cubeSmoothing μ R p, x ∈ coordinateCube d R :=
  ae_lawMixture μ (uniformCube d R) p hμ (uniformCube_ae_mem d R)

theorem cubeSmoothing_density_upper (μ : Measure (Coordinates d)) {R : ℝ} (hR : 1 ≤ R)
    (p C : ℝ≥0) (hp : p ≤ 1) (hμ : μ ≤ (C : ℝ≥0∞) • volume) :
    cubeSmoothing μ R p ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) • volume := by
  have hcube : uniformCube d R ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by
    simpa only [ENNReal.coe_one, one_smul] using uniformCube_density_le_one d hR
  have h := lawMixture_density_bound μ (uniformCube d R) p C 1 hμ hcube
  apply h.trans
  have hcoeff : (1 - p) * C + p * 1 ≤ C + 1 := by
    have hc : (1 - p) * C ≤ C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (tsub_le_self : (1 - p : ℝ≥0) ≤ 1) (show 0 ≤ C from zero_le)
    simpa only [mul_one] using add_le_add hc hp
  intro T
  exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hcoeff) (show (0 : ℝ≥0∞) ≤ volume T from zero_le)

theorem cubeSmoothing_density_lower (μ : Measure (Coordinates d)) (R : ℝ) (p : ℝ≥0) :
    ((p : ℝ≥0∞) * (volume (coordinateCube d R))⁻¹) • volume.restrict (coordinateCube d R) ≤
      cubeSmoothing μ R p := by
  have he : p • uniformCube d R =
      ((p : ℝ≥0∞) * (volume (coordinateCube d R))⁻¹) • volume.restrict (coordinateCube d R) := by
    ext T hT
    change (p : ℝ≥0∞) * ((volume (coordinateCube d R))⁻¹ *
      (volume.restrict (coordinateCube d R)) T) = _
    simp only [Measure.smul_apply, smul_eq_mul, mul_assoc]
  rw [← he]
  exact Measure.le_add_left le_rfl

theorem cubeSmoothing_lower_coefficient_pos (R : ℝ) {p : ℝ≥0} (hp : 0 < p) :
    0 < (p : ℝ≥0∞) * (volume (coordinateCube d R))⁻¹ := by
  apply ENNReal.mul_pos
  · exact ENNReal.coe_ne_zero.mpr hp.ne'
  · exact ENNReal.inv_ne_zero.mpr (coordinateCube_volume_ne_top d R)

theorem cubeSmoothing_lower_coefficient_ne_top {R : ℝ} (hR : 0 < R) (p : ℝ≥0) :
    (p : ℝ≥0∞) * (volume (coordinateCube d R))⁻¹ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr (coordinateCube_volume_ne_zero d hR))

theorem cubeSmoothing_density_upper_on_cube (μ : Measure (Coordinates d)) {R : ℝ} (hR : 1 ≤ R)
    (p C : ℝ≥0) (hp : p ≤ 1) (hμ : μ ≤ (C : ℝ≥0∞) • volume)
    (hs : ∀ᵐ x ∂μ, x ∈ coordinateCube d R) :
    cubeSmoothing μ R p ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) • volume.restrict (coordinateCube d R) := by
  have h := Measure.restrict_mono_measure (cubeSmoothing_density_upper μ hR p C hp hμ) (coordinateCube d R)
  rw [Measure.restrict_eq_self_of_ae_mem (cubeSmoothing_ae_mem μ R p hs), Measure.restrict_smul] at h
  exact h

end EllipticLaw
