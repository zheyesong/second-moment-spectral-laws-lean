module

public import EllipticLaw.Appendix.DiagonalCorrectedTruncation

/-! # Appendix A.5: density above and below on the diagonal support cube -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem DiagonalLaw.correctiveLaw_ae_mem_smoothingCube_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, ∀ᵐ x ∂D.correctiveLaw ell m, x ∈ coordinateCube D.dim (D.smoothingRadius m) := by
  filter_upwards [D.correctiveLaw_uniform_support hell hgap,
    D.smoothingRadius_eventually_ge (Real.sqrt (‖coordinateCovariance D.law‖ + ell / 2) *
      (((D.dim : ℝ) + 1) * Real.sqrt 3))] with m hs hR
  exact hs.mono (fun _ hx => norm_le_mem_coordinateCube (hx.trans hR))

theorem DiagonalLaw.correctedTruncation_ae_mem_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, ∀ᵐ x ∂D.correctedTruncationLaw ell m, x ∈ coordinateCube D.dim (D.smoothingRadius m) := by
  filter_upwards [D.correctiveLaw_ae_mem_smoothingCube_eventually hell hgap,
    exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
      D.truncationSet_monotone D.truncationSet_cover] with m hs hm
  exact ae_lawMixture _ _ _ (D.smoothedTruncation_ae_mem m hm) hs

theorem DiagonalLaw.correctedTruncation_positive_density_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (coordinateCube D.dim (D.smoothingRadius m)) ≤ D.correctedTruncationLaw ell m := by
  filter_upwards [D.correctiveCovariance_eventual_bounds hell hgap] with m hm
  obtain ⟨c, hc, hfinite, hμ⟩ := D.smoothedTruncation_positive_density_on_cube m
  have hp : D.correctionWeight ell m < 1 := by exact_mod_cast hm.2.2.2
  have hcomp : 0 < (1 - D.correctionWeight ell m : ℝ≥0) := tsub_pos_iff_lt.mpr hp
  refine ⟨(((1 - D.correctionWeight ell m : ℝ≥0) : ℝ≥0∞) * c), ?_,
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite, lawMixture_lower_left _ _ _ _ c hμ⟩
  exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hcomp.ne') hc.ne'

theorem DiagonalLaw.correctedTruncation_density_sandwich_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (coordinateCube D.dim (D.smoothingRadius m)) ≤ D.correctedTruncationLaw ell m ∧
      D.correctedTruncationLaw ell m ≤ (C : ℝ≥0∞) • volume.restrict (coordinateCube D.dim (D.smoothingRadius m)) := by
  obtain ⟨C, hC⟩ := D.correctedTruncation_uniform_density_bound hell hgap
  refine ⟨C, ?_⟩
  filter_upwards [hC, D.correctedTruncation_positive_density_eventually hell hgap,
    D.correctedTruncation_ae_mem_eventually hell hgap] with m hupper hlower hs
  obtain ⟨c, hc, hfinite, hlow⟩ := hlower
  refine ⟨c, hc, hfinite, hlow, ?_⟩
  have h := Measure.restrict_mono_measure hupper (coordinateCube D.dim (D.smoothingRadius m))
  rw [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_smul] at h
  exact h

end EllipticLaw
