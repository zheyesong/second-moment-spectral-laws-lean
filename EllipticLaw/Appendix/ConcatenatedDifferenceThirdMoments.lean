module

public import EllipticLaw.Appendix.ConcatenatedThirdMoments
public import EllipticLaw.Appendix.CoordinateDifferenceBounds

/-! # Uniform inverse third moments for concatenated independent differences -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem concatenated_difference_matrix_negativeThirdMoment {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ {η : Type} [Fintype η] (A : η → Fin (blockCoordinateCount d) → ℂ),
      0 < matrixRowEnergy A →
        Integrable (fun x => matrixCoordinateSquareSum A x ^ (-(1 / 6 : ℝ)))
          (concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i))) ∧
        (∫ x, matrixCoordinateSquareSum A x ^ (-(1 / 6 : ℝ))
          ∂(concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i)))) ≤
          K * matrixRowEnergy A ^ (-(1 / 6 : ℝ)) := by
  obtain ⟨K, hK, hbound⟩ := concatenated_matrix_negativeThirdMoment (D := D) (M := 4 * M) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment η _ A hA
  apply hbound d hd hd4 (fun i => coordinateDifferenceLaw (ν i))
    (fun i => coordinateDifferenceLaw_density _ (hD i))
    (fun i => coordinateDifferenceLaw_memLp _ (hMem i)) ?_ A hA
  intro i
  exact (coordinateDifferenceLaw_secondMoment_bound _ (hMem i)).trans (by linarith [hMoment i])

end EllipticLaw
