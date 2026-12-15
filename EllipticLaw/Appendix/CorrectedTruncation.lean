module

public import EllipticLaw.Appendix.CorrectiveCovariance

/-! # Appendix A.5: the final corrective mixture has the exact original covariance -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.correctedTruncationLaw (P : PairLaw) (ell : ℝ) (m : ℕ) : Measure (Coordinates P.dim) :=
  lawMixture (P.smoothedTruncationLaw m) (P.correctiveLaw ell m) (P.correctionWeight ell m)

theorem PairLaw.correctedTruncation_probability_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, IsProbabilityMeasure (P.correctedTruncationLaw ell m) := by
  filter_upwards [P.correctiveCovariance_eventual_bounds hell hgap,
    exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hb hm
  have := P.smoothedTruncation_probability m hm
  exact lawMixture_probability _ _ _ (by exact_mod_cast hb.2.2.2.le)

theorem PairLaw.correctedTruncation_memLp (P : PairLaw) (ell : ℝ) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    MemLp (fun x : Coordinates P.dim => x) 2 (P.correctedTruncationLaw ell m) :=
  memLp_lawMixture _ _ _ (P.smoothedTruncation_memLp m hm) (covarianceCubeLaw_memLp _)

theorem PairLaw.correctedTruncation_centered (P : PairLaw) (ell : ℝ) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    (∫ x : Coordinates P.dim, x ∂P.correctedTruncationLaw ell m) = 0 := by
  have := P.smoothedTruncation_probability m hm
  exact lawMixture_centered _ _ _ ((P.smoothedTruncation_memLp m hm).integrable (by norm_num))
    ((covarianceCubeLaw_memLp _).integrable (by norm_num))
    (P.smoothedTruncation_centered m hm) (P.correctiveLaw_centered ell m)

set_option maxHeartbeats 1000000 in
theorem PairLaw.correctedTruncation_covariance_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, coordinateCovariance (P.correctedTruncationLaw ell m) = coordinateCovariance P.law := by
  filter_upwards [P.correctiveCovariance_eventual_bounds hell hgap, P.correctiveLaw_covariance_eventually hell hgap,
    exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover] with m hb hc hm
  have hp : P.correctionWeight ell m ≤ 1 := by exact_mod_cast hb.2.2.2.le
  have hμ := P.smoothedTruncation_memLp m hm
  have hν := covarianceCubeLaw_memLp (P.correctiveCovariance ell m)
  have hμprod (i j : Fin P.dim) : Integrable (fun x : Coordinates P.dim => x i * x j) (P.smoothedTruncationLaw m) :=
    (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_mul
      (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
  have hνprod (i j : Fin P.dim) : Integrable (fun x : Coordinates P.dim => x i * x j) (P.correctiveLaw ell m) :=
    (hν.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_mul
      (hν.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
  rw [PairLaw.correctedTruncationLaw, lawMixture_covariance_real_coefficients _ _ _ hp hμprod hνprod, hc,
    PairLaw.correctiveCovariance]
  by_cases hzero : (P.correctionWeight ell m : ℝ) = 0
  · have herror : covarianceOperatorError (coordinateCovariance (P.smoothedTruncationLaw m))
        (coordinateCovariance P.law) = 0 := by
      have hw := P.correctionWeight_coe hell m
      rw [hzero] at hw
      have h := (div_eq_zero_iff).mp hw.symm
      rcases h with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      · exact False.elim (hell.ne' h)
    have he := (covarianceOperatorError_eq_zero_iff _ _).mp herror
    simp only [hzero, sub_zero, one_smul, zero_smul, add_zero, he]
  · exact covariance_mixture_exact _ _ hzero

theorem PairLaw.correctedTruncation_uniform_density_bound (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, P.correctedTruncationLaw ell m ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := P.smoothedTruncation_uniform_density_bound
  obtain ⟨D, hD⟩ := P.correctiveLaw_uniform_density_bound hell hgap
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD, P.correctiveCovariance_eventual_bounds hell hgap] with m hm hn hb
  exact lawMixture_density_bound_sum _ _ _ C D (by exact_mod_cast hb.2.2.2.le) hm hn

end EllipticLaw
