module

public import EllipticLaw.Appendix.DiagonalCorrectiveCovariance

/-! # Appendix A.5: exact covariance of the final diagonal laws -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def DiagonalLaw.correctedTruncationLaw (D : DiagonalLaw) (ell : ℝ) (m : ℕ) : Measure (Coordinates D.dim) :=
  lawMixture (D.smoothedTruncationLaw m) (D.correctiveLaw ell m) (D.correctionWeight ell m)

theorem DiagonalLaw.correctedTruncation_probability_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, IsProbabilityMeasure (D.correctedTruncationLaw ell m) := by
  filter_upwards [D.correctiveCovariance_eventual_bounds hell hgap,
    exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
      D.truncationSet_monotone D.truncationSet_cover] with m hb hm
  have := D.smoothedTruncation_probability m hm
  exact lawMixture_probability _ _ _ (by exact_mod_cast hb.2.2.2.le)

theorem DiagonalLaw.correctedTruncation_memLp (D : DiagonalLaw) (ell : ℝ) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    MemLp (fun x : Coordinates D.dim => x) 2 (D.correctedTruncationLaw ell m) :=
  memLp_lawMixture _ _ _ (D.smoothedTruncation_memLp m hm) (covarianceCubeLaw_memLp _)

theorem DiagonalLaw.correctedTruncation_centered (D : DiagonalLaw) (ell : ℝ) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    (∫ x : Coordinates D.dim, x ∂D.correctedTruncationLaw ell m) = 0 := by
  have := D.smoothedTruncation_probability m hm
  exact lawMixture_centered _ _ _ ((D.smoothedTruncation_memLp m hm).integrable (by norm_num))
    ((covarianceCubeLaw_memLp _).integrable (by norm_num))
    (D.smoothedTruncation_centered m hm) (D.correctiveLaw_centered ell m)

theorem DiagonalLaw.correctedTruncation_covariance_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, coordinateCovariance (D.correctedTruncationLaw ell m) = coordinateCovariance D.law := by
  filter_upwards [D.correctiveCovariance_eventual_bounds hell hgap, D.correctiveLaw_covariance_eventually hell hgap,
    exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
      D.truncationSet_monotone D.truncationSet_cover] with m hb hc hm
  have hp : D.correctionWeight ell m ≤ 1 := by exact_mod_cast hb.2.2.2.le
  have hμ := D.smoothedTruncation_memLp m hm
  have hν := covarianceCubeLaw_memLp (D.correctiveCovariance ell m)
  have hμprod (i j : Fin D.dim) : Integrable (fun x : Coordinates D.dim => x i * x j) (D.smoothedTruncationLaw m) :=
    (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_mul
      (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
  have hνprod (i j : Fin D.dim) : Integrable (fun x : Coordinates D.dim => x i * x j) (D.correctiveLaw ell m) :=
    (hν.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_mul
      (hν.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
  rw [DiagonalLaw.correctedTruncationLaw, lawMixture_covariance_real_coefficients _ _ _ hp hμprod hνprod, hc,
    DiagonalLaw.correctiveCovariance]
  by_cases hzero : (D.correctionWeight ell m : ℝ) = 0
  · have herror : covarianceOperatorError (coordinateCovariance (D.smoothedTruncationLaw m))
        (coordinateCovariance D.law) = 0 := by
      have hw := D.correctionWeight_coe hell m
      rw [hzero] at hw
      have h := (div_eq_zero_iff).mp hw.symm
      rcases h with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      · exact False.elim (hell.ne' h)
    have he := (covarianceOperatorError_eq_zero_iff _ _).mp herror
    simp only [hzero, sub_zero, one_smul, zero_smul, add_zero, he]
  · exact covariance_mixture_exact _ _ hzero

theorem DiagonalLaw.correctedTruncation_uniform_density_bound (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, D.correctedTruncationLaw ell m ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := D.smoothedTruncation_uniform_density_bound
  obtain ⟨B, hB⟩ := D.correctiveLaw_uniform_density_bound hell hgap
  refine ⟨C + B, ?_⟩
  filter_upwards [hC, hB, D.correctiveCovariance_eventual_bounds hell hgap] with m hm hn hb
  exact lawMixture_density_bound_sum _ _ _ C B (by exact_mod_cast hb.2.2.2.le) hm hn

end EllipticLaw
