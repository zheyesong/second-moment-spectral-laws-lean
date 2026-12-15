module

public import EllipticLaw.Appendix.CenteredCovarianceConvergence

/-! # Appendix A.5: bounded support after truncation and centering -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def PairLaw.supportInverse (P : PairLaw) : ℂ × ℂ →L[ℝ] Coordinates P.dim :=
  (P.U.prod P.V).leftInverse.toContinuousLinearMap

theorem PairLaw.supportInverse_apply (P : PairLaw) (x : Coordinates P.dim) :
    P.supportInverse (P.U x, P.V x) = x :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr P.faithful) x

theorem PairLaw.truncation_norm_bound (P : PairLaw) (m : ℕ) {x : Coordinates P.dim}
    (hx : x ∈ P.truncationSet m) : ‖x‖ ≤ ‖P.supportInverse‖ * (m : ℝ) := by
  rw [← P.supportInverse_apply x]
  apply P.supportInverse.le_opNorm_of_le
  exact max_le hx.1 hx.2

def DiagonalLaw.supportInverse (D : DiagonalLaw) : ℂ →L[ℝ] Coordinates D.dim :=
  D.label.leftInverse.toContinuousLinearMap

theorem DiagonalLaw.supportInverse_apply (D : DiagonalLaw) (x : Coordinates D.dim) :
    D.supportInverse (D.label x) = x :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.faithful) x

theorem DiagonalLaw.truncation_norm_bound (D : DiagonalLaw) (m : ℕ) {x : Coordinates D.dim}
    (hx : x ∈ D.truncationSet m) : ‖x‖ ≤ ‖D.supportInverse‖ * (m : ℝ) := by
  rw [← D.supportInverse_apply x]
  exact D.supportInverse.le_opNorm_of_le hx

theorem coordinateMean_norm_le (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) : ‖coordinateMean μ‖ ≤ R := by
  simpa only [coordinateMean, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hR

theorem centeredCoordinateLaw_norm_le (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) :
    ∀ᵐ x ∂centeredCoordinateLaw μ, ‖x‖ ≤ 2 * R := by
  have hm := coordinateMean_norm_le μ hR
  unfold centeredCoordinateLaw
  apply (ae_map_iff (centerCoordinates_continuous μ).measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
  filter_upwards [hR] with x hx
  exact (norm_sub_le x (coordinateMean μ)).trans (by linarith)

theorem PairLaw.centeredTruncation_norm_le (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    ∀ᵐ x ∂P.centeredTruncationLaw m, ‖x‖ ≤ 2 * ‖P.supportInverse‖ * (m : ℝ) := by
  have := cond_isProbabilityMeasure (μ := P.law) hm
  have h := centeredCoordinateLaw_norm_le (cond P.law (P.truncationSet m))
    ((P.truncated_marginals_bounded m).mono (fun x hx => P.truncation_norm_bound m hx))
  simpa only [PairLaw.centeredTruncationLaw, mul_assoc] using h

theorem PairLaw.centeredTruncation_uniform_density_bound (P : PairLaw) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop,
      P.centeredTruncationLaw m ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := P.truncated_uniform_density_bound
  exact ⟨C, hC.mono (fun _ hm => centeredCoordinateLaw_density_bound _ C hm)⟩

def DiagonalLaw.centeredTruncationLaw (D : DiagonalLaw) (m : ℕ) : Measure (Coordinates D.dim) :=
  centeredCoordinateLaw (cond D.law (D.truncationSet m))

theorem DiagonalLaw.centeredTruncation_norm_le (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    ∀ᵐ x ∂D.centeredTruncationLaw m, ‖x‖ ≤ 2 * ‖D.supportInverse‖ * (m : ℝ) := by
  have := cond_isProbabilityMeasure (μ := D.law) hm
  have h := centeredCoordinateLaw_norm_le (cond D.law (D.truncationSet m))
    ((ae_cond_mem (D.truncationSet_measurable m)).mono (fun x hx => D.truncation_norm_bound m hx))
  simpa only [DiagonalLaw.centeredTruncationLaw, mul_assoc] using h

theorem DiagonalLaw.centeredTruncation_uniform_density_bound (D : DiagonalLaw) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop,
      D.centeredTruncationLaw m ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := D.truncated_uniform_density_bound
  exact ⟨C, hC.mono (fun _ hm => centeredCoordinateLaw_density_bound _ C hm)⟩

end EllipticLaw
