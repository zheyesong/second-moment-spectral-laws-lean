module

public import EllipticLaw.Appendix.CorrectedCoupling
public import EllipticLaw.Appendix.PairLawReplacement

/-! # Appendix A.5: choose one common tail on which every approximation property holds -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure PairApproximationStage (P : PairLaw) (ell : ℝ) (C : ℝ≥0) (m : ℕ) : Prop where
  truncation_positive : P.law (P.truncationSet m) ≠ 0
  probability : IsProbabilityMeasure (P.correctedTruncationLaw ell m)
  covariance : coordinateCovariance (P.correctedTruncationLaw ell m) = coordinateCovariance P.law
  upper_density : P.correctedTruncationLaw ell m ≤ (C : ℝ≥0∞) • volume
  cube_support : ∀ᵐ x ∂P.correctedTruncationLaw ell m, x ∈ coordinateCube P.dim (P.smoothingRadius m)
  lower_density : ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
    c • volume.restrict (coordinateCube P.dim (P.smoothingRadius m)) ≤ P.correctedTruncationLaw ell m
  original_marginal : Measure.map Prod.fst (P.correctedTruncationCoupling ell m) = P.law
  approximate_marginal : Measure.map Prod.snd (P.correctedTruncationCoupling ell m) = P.correctedTruncationLaw ell m

structure PairApproximationParameters (P : PairLaw) where
  ell : ℝ
  ell_pos : 0 < ell
  gap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law
  start : ℕ
  densityBound : ℝ≥0
  stages : ∀ m, start ≤ m → PairApproximationStage P ell densityBound m

theorem PairLaw.approximationParameters_nonempty (P : PairLaw) : Nonempty (PairApproximationParameters P) := by
  obtain ⟨ell, hell, hgap⟩ := P.exists_correction_gap
  obtain ⟨C, hC⟩ := P.correctedTruncation_uniform_density_bound hell hgap
  have hs : ∀ᶠ m in atTop, PairApproximationStage P ell C m := by
    filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover,
      P.correctedTruncation_probability_eventually hell hgap,
      P.correctedTruncation_covariance_eventually hell hgap, hC,
      P.correctedTruncation_ae_mem_eventually hell hgap,
      P.correctedTruncation_positive_density_eventually hell hgap,
      P.correctedTruncationCoupling_fst_eventually hell hgap,
      P.correctedTruncationCoupling_snd_eventually ell] with m hm hp hc hd hsup hlow hfst hsnd
    exact ⟨hm, hp, hc, hd, hsup, hlow, hfst, hsnd⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hs
  exact ⟨{
    ell := ell
    ell_pos := hell
    gap := hgap
    start := N
    densityBound := C
    stages := hN
  }⟩

def PairLaw.approximationParameters (P : PairLaw) : PairApproximationParameters P :=
  Classical.choice P.approximationParameters_nonempty

theorem PairLaw.approximationStage (P : PairLaw) (n : ℕ) :
    PairApproximationStage P P.approximationParameters.ell P.approximationParameters.densityBound
      (n + P.approximationParameters.start) :=
  P.approximationParameters.stages _ (by omega)

end EllipticLaw
