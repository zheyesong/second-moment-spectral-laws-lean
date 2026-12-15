module

public import EllipticLaw.Appendix.EuclideanProductLogSobolev
public import EllipticLaw.Appendix.BoundedApproximationLogSobolev

/-! # Dimension-uniform LSI for any number of independent auxiliary blocks -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def euclideanBlockDimension (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => euclideanBlockDimension d k + d

theorem euclideanBlockDimension_eq (d k : ℕ) : euclideanBlockDimension d k = k * d := by
  induction k with
  | zero => simp only [euclideanBlockDimension, Nat.zero_mul]
  | succ k ih => simp only [euclideanBlockDimension, ih, Nat.succ_mul]

def euclideanBlockLaw {d : ℕ} (μ : Measure (Coordinates d)) :
    (k : ℕ) → Measure (Coordinates (euclideanBlockDimension d k))
  | 0 => Measure.dirac 0
  | k + 1 => euclideanProductLaw (euclideanBlockLaw μ k) μ

instance euclideanBlockLaw_probability {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] (k : ℕ) : IsProbabilityMeasure (euclideanBlockLaw μ k) := by
  induction k with
  | zero => dsimp only [euclideanBlockLaw]; infer_instance
  | succ k ih =>
    have : IsProbabilityMeasure (euclideanBlockLaw μ k) := ih
    simpa only [euclideanBlockLaw, euclideanBlockDimension] using!
      euclideanProductLaw_probability (euclideanBlockLaw μ k) μ

theorem dirac_logSobolev {d : ℕ} (x : Coordinates d) {C : ℝ} (hC : 0 ≤ C) :
    HasLogSobolev (Measure.dirac x) C := by
  refine ⟨hC, fun f hf => ?_⟩
  simp only [functionalEntropy, integral_dirac, sub_self]
  exact mul_nonneg hC (sq_nonneg _)

theorem euclideanBlockLaw_ae_norm_bounded {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (k : ℕ) :
    ∃ R : ℝ, ∀ᵐ x ∂euclideanBlockLaw μ k, ‖x‖ ≤ R := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [euclideanBlockLaw]
    exact (ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)).mpr (by simp)
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    exact euclideanProductLaw_ae_norm_bounded (euclideanBlockLaw μ k) μ hR hs

theorem HasLogSobolev.independent_blocks {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C) (k : ℕ) :
    HasLogSobolev (euclideanBlockLaw μ k) C := by
  induction k with
  | zero => exact dirac_logSobolev 0 hLSI.1
  | succ k ih =>
    obtain ⟨R, hR⟩ := euclideanBlockLaw_ae_norm_bounded μ hs k
    have hh := HasLogSobolev.euclidean_product (euclideanBlockLaw μ k) μ hR hs ih hLSI
    simpa only [max_self, euclideanBlockLaw, euclideanBlockDimension] using! hh

def independentApproximationCoordinateLaw (P : PairLaw) (D : DiagonalLaw) (m pairs diagonals : ℕ) :
    Measure (Coordinates
      (euclideanBlockDimension (P.boundedApproximation m).dim pairs +
        euclideanBlockDimension (D.boundedApproximation m).dim diagonals)) :=
  euclideanProductLaw (euclideanBlockLaw (P.boundedApproximation m).law pairs)
    (euclideanBlockLaw (D.boundedApproximation m).law diagonals)

instance independentApproximationCoordinateLaw_probability (P : PairLaw) (D : DiagonalLaw)
    (m pairs diagonals : ℕ) :
    IsProbabilityMeasure (independentApproximationCoordinateLaw P D m pairs diagonals) :=
  inferInstanceAs (IsProbabilityMeasure (euclideanProductLaw
    (euclideanBlockLaw (P.boundedApproximation m).law pairs)
    (euclideanBlockLaw (D.boundedApproximation m).law diagonals)))

theorem independentApproximationCoordinateLaw_logSobolev (P : PairLaw) (D : DiagonalLaw) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ pairs diagonals : ℕ,
      HasLogSobolev (independentApproximationCoordinateLaw P D m pairs diagonals) C := by
  obtain ⟨CP, hCP, hP⟩ := P.boundedApproximation_logSobolev m
  obtain ⟨CD, hCD, hD⟩ := D.boundedApproximation_logSobolev m
  obtain ⟨BP, hBP⟩ := P.boundedApproximation_bounded_support m
  obtain ⟨BD, hBD⟩ := D.boundedApproximation_bounded_support m
  refine ⟨max CP CD, hCP.trans_le (le_max_left _ _), ?_⟩
  intro pairs diagonals
  obtain ⟨RP, hRP⟩ := euclideanBlockLaw_ae_norm_bounded _ hBP pairs
  obtain ⟨RD, hRD⟩ := euclideanBlockLaw_ae_norm_bounded _ hBD diagonals
  exact HasLogSobolev.euclidean_product _ _ hRP hRD
    (hP.independent_blocks _ hBP pairs) (hD.independent_blocks _ hBD diagonals)

end EllipticLaw
