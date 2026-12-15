module

public import EllipticLaw.Appendix.ConcatenatedCoordinateConcentration
public import EllipticLaw.Appendix.IndependentImprovedCoordinateSmallBall

/-! # The paper's inverse `1/3` moment for arbitrary independent block concatenations -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem concatenated_coordinate_improvedPowerSmallBall {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖^2 ∂(ν i)) ≤ M) →
      ∀ l : Fin (blockCoordinateCount d) → ℂ, coefficientEnergy l = 1 → ∀ z : ℂ,
        HasPowerSmallBall (concatenatedCoordinateLaw d ν)
          (fun x => coordinateLinearForm l (fun j => x j)-z) A (3/8) := by
  obtain ⟨A,hA,hh⟩ := independent_coordinate_improvedPowerSmallBall (D := D) hM
  refine ⟨A,hA,?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment l hl z
  apply (powerSmallBall_map_iff (measurable_flattenCoordinateBlocks d) (by unfold coordinateLinearForm; fun_prop)).mpr
  have he : (∑ i, coefficientEnergy (fun j => l (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩))) = 1 :=
    (flattened_coefficientEnergy d l).trans hl
  have hs := hh d hd hd4 ν hD hMem hMoment
    (fun i j => l (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩)) he z
  simpa only [flattened_coordinateLinearForm] using hs

theorem concatenated_matrix_negativeThirdMoment {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖^2 ∂(ν i)) ≤ M) →
      ∀ {η : Type} [Fintype η] (A : η → Fin (blockCoordinateCount d) → ℂ),
      0 < matrixRowEnergy A →
        Integrable (fun x => matrixCoordinateSquareSum A x ^ (-(1/6:ℝ))) (concatenatedCoordinateLaw d ν) ∧
        (∫ x, matrixCoordinateSquareSum A x ^ (-(1/6:ℝ)) ∂(concatenatedCoordinateLaw d ν)) ≤
          K * matrixRowEnergy A ^ (-(1/6:ℝ)) := by
  obtain ⟨C,hC,hh⟩ := concatenated_coordinate_improvedPowerSmallBall (D := D) hM
  let J := ∫ t : ℝ in Set.Ioi 0, (t+1)^(-(3/8:ℝ)/(1/3:ℝ))
  have hJ : 0 ≤ J := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact Real.rpow_nonneg (by linarith : 0 ≤ t+1) _
  let K := 1+C*J
  have hK : 1 ≤ K := by dsimp [K]; linarith [mul_nonneg hC.le hJ]
  refine ⟨K,hK,?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment η _ A hA
  have hp : ∀ l : Fin (blockCoordinateCount d) → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂(concatenatedCoordinateLaw d ν), coordinateLinearForm l (fun j => x j) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun j => x j)‖^(-(1/3:ℝ))) (concatenatedCoordinateLaw d ν) ∧
      (∫ x, ‖coordinateLinearForm l (fun j => x j)‖^(-(1/3:ℝ)) ∂(concatenatedCoordinateLaw d ν)) ≤ K := by
    intro l hl
    have hs := hh d hd hd4 ν hD hMem hMoment l hl 0
    simp only [sub_zero] at hs
    refine ⟨hs.ae_ne_zero (by norm_num),?_⟩
    exact hs.negativeMoment_integrable_bound (by unfold coordinateLinearForm; fun_prop) hC.le
      (by norm_num : (0:ℝ) < 1/3) (by norm_num : (1/3:ℝ) < 3/8)
  simpa only [show (-(1/3:ℝ)/2) = -(1/6:ℝ) by norm_num] using
    matrix_negativeMoment_bound (concatenatedCoordinateLaw d ν) A hA (by norm_num) hK hp

end EllipticLaw
