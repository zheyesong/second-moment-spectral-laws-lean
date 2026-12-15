module

public import EllipticLaw.Appendix.LogSobolevPerturbation

/-! # Appendix A.5: bounded cube densities and log-Sobolev transfer -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem cube_density_ratio {d : ℕ} (μ : Measure (Coordinates d))
    {R : ℝ} (hR : 0 < R) (hs : ∀ᵐ x ∂μ, x ∈ coordinateCube d R)
    (C : ℝ≥0) (hupper : μ ≤ (C : ℝ≥0∞) • volume)
    (l : ℝ≥0∞) (hl : 0 < l) (hltop : l ≠ ⊤)
    (hlower : l • volume.restrict (coordinateCube d R) ≤ μ) :
    ∃ c D : ℝ≥0, 0 < c ∧ c • uniformCube d R ≤ μ ∧ μ ≤ D • uniformCube d R := by
  let V := volume (coordinateCube d R)
  have hv0 : V ≠ 0 := coordinateCube_volume_ne_zero d hR
  have hvtop : V ≠ ⊤ := coordinateCube_volume_ne_top d R
  have hL : (l.toNNReal : ℝ≥0∞) = l := ENNReal.coe_toNNReal hltop
  have hV : (V.toNNReal : ℝ≥0∞) = V := ENNReal.coe_toNNReal hvtop
  have hlp : 0 < l.toNNReal := by
    exact_mod_cast (show (0 : ℝ≥0∞) < (l.toNNReal : ℝ≥0∞) by rw [hL]; exact hl)
  have hvp : 0 < V.toNNReal := by
    exact_mod_cast (show (0 : ℝ≥0∞) < (V.toNNReal : ℝ≥0∞) by rw [hV]; exact pos_iff_ne_zero.mpr hv0)
  have he : V.toNNReal • uniformCube d R = volume.restrict (coordinateCube d R) := by
    rw [← Measure.coe_nnreal_smul, uniformCube, ProbabilityTheory.cond, smul_smul, hV,
      ENNReal.mul_inv_cancel hv0 hvtop, one_smul]
  have hu := Measure.restrict_mono_measure hupper (coordinateCube d R)
  rw [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_smul] at hu
  refine ⟨l.toNNReal * V.toNNReal, C * V.toNNReal, mul_pos hlp hvp, ?_, ?_⟩
  · calc
      _ = l • volume.restrict (coordinateCube d R) := by
        rw [mul_smul, he, ← Measure.coe_nnreal_smul, hL]
      _ ≤ μ := hlower
  · calc
      μ ≤ (C : ℝ≥0∞) • volume.restrict (coordinateCube d R) := hu
      _ = (C * V.toNNReal) • uniformCube d R := by
        rw [mul_smul, he]
        rfl

theorem cube_bounded_density_hasLogSobolev {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R)
    (hs : ∀ᵐ x ∂μ, x ∈ coordinateCube d R)
    (hupper : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (hlower : ∃ l : ℝ≥0∞, 0 < l ∧ l ≠ ⊤ ∧ l • volume.restrict (coordinateCube d R) ≤ μ) :
    ∃ C : ℝ, 0 < C ∧ HasLogSobolev μ C := by
  obtain ⟨D, hD⟩ := hupper
  obtain ⟨l, hl, hltop, hlow⟩ := hlower
  obtain ⟨c, A, hc, hlo, hhi⟩ := cube_density_ratio μ hR hs D hD l hl hltop hlow
  have hp : IsProbabilityMeasure (uniformCube d R) := uniformCube_probability d hR
  have hh := HasLogSobolev.bounded_perturbation μ (uniformCube d R) c A hc hlo hhi
    (uniformCube_norm_le d hR.le) (uniformCube_logSobolev d hR)
  refine ⟨((A : ℝ) / (c : ℝ)) * (16 * R ^ 2) + 1, by linarith [hh.1], ?_⟩
  exact hh.mono_constant (by linarith)

end EllipticLaw
