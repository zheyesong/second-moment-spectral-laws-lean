module

public import EllipticLaw.Appendix.MatrixInverseThirdNorm
public import EllipticLaw.Appendix.MatrixProjectionNonzero

/-! # Extended nonnegative inverse moments, infinite at a zero matrix image -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem lintegral_inverse_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (p : ℝ) (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hi : Integrable (fun x => f x ^ (-p)) μ) :
    (∫⁻ x, (ENNReal.ofReal (f x)) ^ (-p) ∂μ) = ENNReal.ofReal (∫ x, f x ^ (-p) ∂μ) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ (-p)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with x hx
      exact ENNReal.ofReal_rpow_of_pos hx
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hi
      (hpos.mono (fun x hx => Real.rpow_nonneg hx.le _))).symm

theorem coordinateMatrixImage_ae_ne_zero {η : Type*} [Fintype η] {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {C α : ℝ} (hα : 0 < α)
    (hSB : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)) C α)
    (A : η → Fin d → ℂ) (hA : A ≠ 0) :
    ∀ᵐ x ∂μ, coordinateMatrixImage A x ≠ 0 := by
  have hh := matrixCoordinateSquareSum_ae_pos μ hα hSB A (matrixRowEnergy_pos_of_ne_zero A hA)
  filter_upwards [hh] with x hx
  intro he
  rw [← coordinateMatrixImage_norm_sq, he, norm_zero, zero_pow (by norm_num)] at hx
  exact lt_irrefl 0 hx

theorem concatenated_matrix_inverse_third_extended_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ {η : Type} [Fintype η] (A : η → Fin (blockCoordinateCount d) → ℂ), A ≠ 0 →
        (∀ᵐ x ∂(concatenatedCoordinateLaw d ν), coordinateMatrixImage A x ≠ 0) ∧
        (∫⁻ x, (ENNReal.ofReal ‖coordinateMatrixImage A x‖) ^ (-(1 / 3 : ℝ))
          ∂(concatenatedCoordinateLaw d ν)) ≤
          ENNReal.ofReal (K * (Real.sqrt (matrixFrobeniusSq A)) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hProj⟩ := concatenated_coordinate_improvedPowerSmallBall (D := D) hM
  obtain ⟨K, hK, hBound⟩ := concatenated_matrix_inverse_third_bound (D := D) hM
  refine ⟨K, hK, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment η _ A hA
  have hp : ∀ l : Fin (blockCoordinateCount d) → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall (concatenatedCoordinateLaw d ν)
        (fun x => coordinateLinearForm l (fun j => x j)) C (3 / 8) := by
    intro l hl
    simpa only [sub_zero] using hProj d hd hd4 ν hD hMem hMoment l hl 0
  have hne := coordinateMatrixImage_ae_ne_zero (concatenatedCoordinateLaw d ν)
    (by norm_num : (0 : ℝ) < 3 / 8) hp A hA
  obtain ⟨hi, hb⟩ := hBound d hd hd4 ν hD hMem hMoment A hA
  refine ⟨hne, ?_⟩
  rw [lintegral_inverse_rpow_eq_integral _ _ (1 / 3)
    (hne.mono (fun x hx => norm_pos_iff.mpr hx)) hi]
  exact ENNReal.ofReal_le_ofReal hb

theorem concatenated_difference_matrix_inverse_third_extended_bound {D : ℝ≥0} {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ {η : Type} [Fintype η] (A : η → Fin (blockCoordinateCount d) → ℂ), A ≠ 0 →
        (∀ᵐ x ∂(concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i))),
          coordinateMatrixImage A x ≠ 0) ∧
        (∫⁻ x, (ENNReal.ofReal ‖coordinateMatrixImage A x‖) ^ (-(1 / 3 : ℝ))
          ∂(concatenatedCoordinateLaw d (fun i => coordinateDifferenceLaw (ν i)))) ≤
          ENNReal.ofReal (K * (Real.sqrt (matrixFrobeniusSq A)) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨K, hK, hh⟩ := concatenated_matrix_inverse_third_extended_bound (D := D) (M := 4 * M) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment η _ A hA
  apply hh d hd hd4 (fun i => coordinateDifferenceLaw (ν i))
    (fun i => coordinateDifferenceLaw_density _ (hD i))
    (fun i => coordinateDifferenceLaw_memLp _ (hMem i)) ?_ A hA
  intro i
  exact (coordinateDifferenceLaw_secondMoment_bound _ (hMem i)).trans (by linarith [hMoment i])

end EllipticLaw
