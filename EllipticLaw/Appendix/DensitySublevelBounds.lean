module

public import EllipticLaw.Appendix.QuadraticIntervalSublevel

/-! # Appendix A.3: bounded density and a second moment convert interval lengths to probabilities -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem density_measureReal_le_of_volume_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • ν)
    {E : Set Ω} {B : ℝ} (hB : 0 ≤ B) (hv : ν E ≤ ENNReal.ofReal B) :
    μ.real E ≤ (D : ℝ) * B := by
  have hbound : μ E ≤ ENNReal.ofReal ((D : ℝ) * B) := by
    calc
      _ ≤ (D : ℝ≥0∞) * ν E := hD E
      _ ≤ (D : ℝ≥0∞) * ENNReal.ofReal B := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg D.coe_nonneg hB)] using h

theorem scalar_interval_complement_secondMoment_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun t : ℝ => t ^ 2) μ) {R : ℝ} (hR : 0 < R) :
    μ.real (Set.Icc (-R) R)ᶜ ≤ (∫ t : ℝ, t ^ 2 ∂μ) / R ^ 2 := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun t : ℝ => sq_nonneg t)) hμ (R ^ 2)
  have hsub : (Set.Icc (-R) R)ᶜ ⊆ {t : ℝ | R ^ 2 ≤ t ^ 2} := by
    intro t ht
    have habs : R < |t| := by
      apply lt_of_not_ge
      intro h
      exact ht (abs_le.mp h)
    have habs2 := sq_abs t
    have hn := abs_nonneg t
    dsimp only [Set.mem_ofPred_eq]
    nlinarith
  have hmono := measureReal_mono (μ := μ) hsub
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg R)]

theorem scalar_density_interval_probability_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (hμ : Integrable (fun t : ℝ => t ^ 2) μ) (E : Set ℝ) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hv : volume (Set.Icc (-R) R ∩ E) ≤ ENNReal.ofReal B) :
    μ.real E ≤ (D : ℝ) * B + (∫ t : ℝ, t ^ 2 ∂μ) / R ^ 2 := by
  have hsub : E ⊆ (Set.Icc (-R) R ∩ E) ∪ (Set.Icc (-R) R)ᶜ := by
    intro t ht
    by_cases hi : t ∈ Set.Icc (-R) R
    · exact Or.inl ⟨hi, ht⟩
    · exact Or.inr hi
  calc
    μ.real E ≤ μ.real ((Set.Icc (-R) R ∩ E) ∪ (Set.Icc (-R) R)ᶜ) := measureReal_mono hsub
    _ ≤ μ.real (Set.Icc (-R) R ∩ E) + μ.real (Set.Icc (-R) R)ᶜ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (density_measureReal_le_of_volume_le μ volume hD hB hv)
      (scalar_interval_complement_secondMoment_bound μ hμ hR)

end EllipticLaw
