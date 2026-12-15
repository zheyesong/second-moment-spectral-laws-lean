module

public import EllipticLaw.Appendix.CorrectedTruncation

/-! # Appendix A.5: the covariance repair keeps positive density throughout its support cube -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem lawMixture_lower_left {Ω : Type*} [MeasurableSpace Ω]
    (μ ν ρ : Measure Ω) (p : ℝ≥0) (c : ℝ≥0∞) (hc : c • ρ ≤ μ) :
    (((1 - p : ℝ≥0) : ℝ≥0∞) * c) • ρ ≤ lawMixture μ ν p := by
  have he : (1 - p) • (c • ρ) = (((1 - p : ℝ≥0) : ℝ≥0∞) * c) • ρ := by
    ext T hT
    change ((1 - p : ℝ≥0) : ℝ≥0∞) * (c * ρ T) = _
    simp only [Measure.smul_apply, smul_eq_mul, mul_assoc]
  rw [← he]
  exact (smul_le_smul_left (1 - p) hc).trans (Measure.le_add_right le_rfl)

theorem PairLaw.correctiveLaw_ae_mem_smoothingCube_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, ∀ᵐ x ∂P.correctiveLaw ell m, x ∈ coordinateCube P.dim (P.smoothingRadius m) := by
  filter_upwards [P.correctiveLaw_uniform_support hell hgap,
    P.smoothingRadius_eventually_ge (Real.sqrt (‖coordinateCovariance P.law‖ + ell / 2) *
      (((P.dim : ℝ) + 1) * Real.sqrt 3))] with m hs hR
  exact hs.mono (fun _ hx => norm_le_mem_coordinateCube (hx.trans hR))

theorem PairLaw.correctedTruncation_ae_mem_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, ∀ᵐ x ∂P.correctedTruncationLaw ell m, x ∈ coordinateCube P.dim (P.smoothingRadius m) := by
  filter_upwards [P.correctiveLaw_ae_mem_smoothingCube_eventually hell hgap,
    exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hs hm
  exact ae_lawMixture _ _ _ (P.smoothedTruncation_ae_mem m hm) hs

theorem PairLaw.correctedTruncation_positive_density_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (coordinateCube P.dim (P.smoothingRadius m)) ≤ P.correctedTruncationLaw ell m := by
  filter_upwards [P.correctiveCovariance_eventual_bounds hell hgap] with m hm
  obtain ⟨c, hc, hfinite, hμ⟩ := P.smoothedTruncation_positive_density_on_cube m
  have hp : P.correctionWeight ell m < 1 := by exact_mod_cast hm.2.2.2
  have hcomp : 0 < (1 - P.correctionWeight ell m : ℝ≥0) := tsub_pos_iff_lt.mpr hp
  refine ⟨(((1 - P.correctionWeight ell m : ℝ≥0) : ℝ≥0∞) * c), ?_,
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite, lawMixture_lower_left _ _ _ _ c hμ⟩
  exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hcomp.ne') hc.ne'

theorem PairLaw.correctedTruncation_density_sandwich_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (coordinateCube P.dim (P.smoothingRadius m)) ≤ P.correctedTruncationLaw ell m ∧
      P.correctedTruncationLaw ell m ≤ (C : ℝ≥0∞) • volume.restrict (coordinateCube P.dim (P.smoothingRadius m)) := by
  obtain ⟨C, hC⟩ := P.correctedTruncation_uniform_density_bound hell hgap
  refine ⟨C, ?_⟩
  filter_upwards [hC, P.correctedTruncation_positive_density_eventually hell hgap,
    P.correctedTruncation_ae_mem_eventually hell hgap] with m hupper hlower hs
  obtain ⟨c, hc, hfinite, hlow⟩ := hlower
  refine ⟨c, hc, hfinite, hlow, ?_⟩
  have h := Measure.restrict_mono_measure hupper (coordinateCube P.dim (P.smoothingRadius m))
  rw [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_smul] at h
  exact h

end EllipticLaw
