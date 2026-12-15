module

public import EllipticLaw.Appendix.ConcatenatedCoordinateConcentration
public import EllipticLaw.Appendix.IndependentExactCoordinateSmallBall
public import EllipticLaw.Appendix.CoordinateDifferenceBounds

/-! # Exact two-fifths concentration for arbitrary independent block concatenations -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem concatenated_coordinate_exactPowerSmallBall {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖^2 ∂(ν i)) ≤ M) →
      ∀ l : Fin (blockCoordinateCount d) → ℂ, coefficientEnergy l = 1 → ∀ z : ℂ,
        HasPowerSmallBall (concatenatedCoordinateLaw d ν)
          (fun x => coordinateLinearForm l (fun j => x j)-z) A (2/5) := by
  obtain ⟨A,hA,hh⟩ := independent_coordinate_exactPowerSmallBall (D := D) hM
  refine ⟨A,hA,?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment l hl z
  apply (powerSmallBall_map_iff (measurable_flattenCoordinateBlocks d) (by unfold coordinateLinearForm; fun_prop)).mpr
  have he : (∑ i, coefficientEnergy (fun j => l (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩))) = 1 :=
    (flattened_coefficientEnergy d l).trans hl
  have hs := hh d hd hd4 ν hD hMem hMoment
    (fun i j => l (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩)) he z
  simpa only [flattened_coordinateLinearForm] using hs

theorem concatenated_difference_coordinate_exactPowerSmallBall {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ l : Fin (blockCoordinateCount d) → ℂ, coefficientEnergy l = 1 → ∀ z : ℂ,
        HasPowerSmallBall (concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i)))
          (fun x => coordinateLinearForm l (fun j => x j) - z) A (2 / 5) := by
  obtain ⟨A, hA, hbound⟩ := concatenated_coordinate_exactPowerSmallBall (D := D) (M := 4 * M) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment l hl z
  apply hbound d hd hd4 (fun i => coordinateDifferenceLaw (ν i))
    (fun i => coordinateDifferenceLaw_density _ (hD i))
    (fun i => coordinateDifferenceLaw_memLp _ (hMem i)) ?_ l hl z
  intro i
  exact (coordinateDifferenceLaw_secondMoment_bound _ (hMem i)).trans (by linarith [hMoment i])

end EllipticLaw
