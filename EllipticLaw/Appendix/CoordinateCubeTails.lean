module

public import EllipticLaw.Appendix.CoordinateSlabVolume

/-! # Appendix A.3: second-moment control outside a coordinate cube -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realCoordinateSquareSum {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

theorem realCoordinateSquareSum_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ realCoordinateSquareSum x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coordinateCube_complement_secondMoment_bound {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (hμ : Integrable realCoordinateSquareSum μ) {R : ℝ} (hR : 0 < R) :
    μ.real (realCoordinateCube n R)ᶜ ≤ (∫ x, realCoordinateSquareSum x ∂μ) / R ^ 2 := by
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ realCoordinateSquareSum_nonneg) hμ (R ^ 2)
  have hsub : (realCoordinateCube n R)ᶜ ⊆ {x : Fin n → ℝ | R ^ 2 ≤ realCoordinateSquareSum x} := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, R < |x i| := by
      simpa only [realCoordinateCube, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] using hx
    have hs : (x i) ^ 2 ≤ realCoordinateSquareSum x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have habs := sq_abs (x i)
    change R ^ 2 ≤ realCoordinateSquareSum x
    nlinarith [abs_nonneg (x i)]
  have hmono := measureReal_mono (μ := μ) hsub
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg R)]

theorem coordinate_density_cube_probability_bound {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (hμ : Integrable realCoordinateSquareSum μ) (E : Set (Fin n → ℝ)) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hv : volume (realCoordinateCube n R ∩ E) ≤ ENNReal.ofReal B) :
    μ.real E ≤ (D : ℝ) * B + (∫ x, realCoordinateSquareSum x ∂μ) / R ^ 2 := by
  have hsub : E ⊆ (realCoordinateCube n R ∩ E) ∪ (realCoordinateCube n R)ᶜ := by
    intro x hx
    by_cases hi : x ∈ realCoordinateCube n R
    · exact Or.inl ⟨hi, hx⟩
    · exact Or.inr hi
  calc
    μ.real E ≤ μ.real ((realCoordinateCube n R ∩ E) ∪ (realCoordinateCube n R)ᶜ) := measureReal_mono hsub
    _ ≤ μ.real (realCoordinateCube n R ∩ E) + μ.real (realCoordinateCube n R)ᶜ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (density_measureReal_le_of_volume_le μ volume hD hB hv)
      (coordinateCube_complement_secondMoment_bound μ hμ hR)

end EllipticLaw
