module

public import EllipticLaw.Appendix.GaussianMoments

/-! # Bounded densities of finite products of nondegenerate real Gaussians -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussianReal_bounded_density (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ D : ℝ≥0, gaussianReal m v ≤ (D : ℝ≥0∞) • volume := by
  let D : ℝ≥0 := ⟨(Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹, by positivity⟩
  refine ⟨D, ?_⟩
  rw [gaussianReal_of_var_ne_zero m hv, ← withDensity_const]
  apply withDensity_mono
  apply ae_of_all
  intro x
  change ENNReal.ofReal (gaussianPDFReal m v x) ≤ (D : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)]) (by positivity))
  change (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
    Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  exact mul_le_of_le_one_right (by positivity) he

theorem finite_product_bounded_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∃ D : ℝ≥0, μ ≤ (D : ℝ≥0∞) • volume) (n : ℕ) :
    ∃ D : ℝ≥0, Measure.pi (fun _ : Fin n => μ) ≤ (D : ℝ≥0∞) • volume := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [ENNReal.coe_one, one_smul, Measure.pi_of_empty _ 0, Measure.volume_pi_eq_dirac 0, le_refl]
  | succ n ih =>
    obtain ⟨D, hD⟩ := hμ
    obtain ⟨B, hB⟩ := ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
        (μ.prod (Measure.pi (fun _ : Fin n => μ))) := measurePreserving_piFinSuccAbove _ 0
    have hev : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
    have hp := Measure.prod_mono hD hB
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hp
    have hh := Measure.map_mono hp e.symm.measurable
    have hvol : Measure.map e.symm ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) =
        (volume : Measure (Fin (n + 1) → ℝ)) := by
      exact (MeasurePreserving.symm e hev).map_eq
    rw [Measure.map_smul _ e.symm.measurable.aemeasurable,
      (MeasurePreserving.symm e he).map_eq, hvol] at hh
    refine ⟨D * B, ?_⟩
    simpa only [ENNReal.coe_mul] using hh

def gaussianCoordinateLaw (n : ℕ) (v : ℝ≥0) : Measure (Coordinates n) :=
  Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : Fin n => gaussianReal 0 v))

instance gaussianCoordinateLaw_probability (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianCoordinateLaw n v) := by
  unfold gaussianCoordinateLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem gaussianCoordinateLaw_bounded_density (n : ℕ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ D : ℝ≥0, gaussianCoordinateLaw n v ≤ (D : ℝ≥0∞) • volume := by
  obtain ⟨D, hD⟩ := finite_product_bounded_density (gaussianReal 0 v) (gaussianReal_bounded_density 0 v hv) n
  refine ⟨D, ?_⟩
  have hm := (PiLp.volume_preserving_toLp (Fin n)).measurable
  have hh := Measure.map_mono hD hm
  rw [Measure.map_smul _ hm.aemeasurable, (PiLp.volume_preserving_toLp (Fin n)).map_eq] at hh
  exact hh

end EllipticLaw
