module

public import EllipticLaw.Appendix.DiagonalCorrectedCoupling
public import EllipticLaw.Appendix.DiagonalLawReplacement

/-! # Appendix A.5: choose one common tail on which every approximation property holds -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure DiagonalApproximationStage (D : DiagonalLaw) (ell : ℝ) (C : ℝ≥0) (m : ℕ) : Prop where
  truncation_positive : D.law (D.truncationSet m) ≠ 0
  probability : IsProbabilityMeasure (D.correctedTruncationLaw ell m)
  covariance : coordinateCovariance (D.correctedTruncationLaw ell m) = coordinateCovariance D.law
  upper_density : D.correctedTruncationLaw ell m ≤ (C : ℝ≥0∞) • volume
  cube_support : ∀ᵐ x ∂D.correctedTruncationLaw ell m, x ∈ coordinateCube D.dim (D.smoothingRadius m)
  lower_density : ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
    c • volume.restrict (coordinateCube D.dim (D.smoothingRadius m)) ≤ D.correctedTruncationLaw ell m
  original_marginal : Measure.map Prod.fst (D.correctedTruncationCoupling ell m) = D.law
  approximate_marginal : Measure.map Prod.snd (D.correctedTruncationCoupling ell m) = D.correctedTruncationLaw ell m

structure DiagonalApproximationParameters (D : DiagonalLaw) where
  ell : ℝ
  ell_pos : 0 < ell
  gap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law
  start : ℕ
  densityBound : ℝ≥0
  stages : ∀ m, start ≤ m → DiagonalApproximationStage D ell densityBound m

theorem DiagonalLaw.approximationParameters_nonempty (D : DiagonalLaw) : Nonempty (DiagonalApproximationParameters D) := by
  obtain ⟨ell, hell, hgap⟩ := D.exists_correction_gap
  obtain ⟨C, hC⟩ := D.correctedTruncation_uniform_density_bound hell hgap
  have hs : ∀ᶠ m in atTop, DiagonalApproximationStage D ell C m := by
    filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
      D.truncationSet_monotone D.truncationSet_cover,
      D.correctedTruncation_probability_eventually hell hgap,
      D.correctedTruncation_covariance_eventually hell hgap, hC,
      D.correctedTruncation_ae_mem_eventually hell hgap,
      D.correctedTruncation_positive_density_eventually hell hgap,
      D.correctedTruncationCoupling_fst_eventually hell hgap,
      D.correctedTruncationCoupling_snd_eventually ell] with m hm hp hc hd hsup hlow hfst hsnd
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

def DiagonalLaw.approximationParameters (D : DiagonalLaw) : DiagonalApproximationParameters D :=
  Classical.choice D.approximationParameters_nonempty

theorem DiagonalLaw.approximationStage (D : DiagonalLaw) (n : ℕ) :
    DiagonalApproximationStage D D.approximationParameters.ell D.approximationParameters.densityBound
      (n + D.approximationParameters.start) :=
  D.approximationParameters.stages _ (by omega)

end EllipticLaw
