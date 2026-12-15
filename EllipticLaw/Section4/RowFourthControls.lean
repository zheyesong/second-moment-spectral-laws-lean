module

public import EllipticLaw.Section4.RowParitySupport

/-! # Direct row fourth-product estimates from scalar mixed moments -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure RowFourthControls (μ : ι → Measure ℂ) (e : ι → ℂ → ℂ) (diag : ι) (V k : ι → ℝ) : Prop where
  variance_nonneg : ∀ j, 0 ≤ V j
  fourthRatio_nonneg : ∀ j, 0 ≤ k j
  mixed_integrable : ∀ j a b, Integrable (fun z => e j z ^ a * conj (e j z) ^ b) (μ j)
  odd_zero : ∀ j, j ≠ diag → ∀ a b, a + b = 1 ∨ a + b = 3 →
    (∫ z, e j z ^ a * conj (e j z) ^ b ∂μ j) = 0
  second_bound : ∀ j a b, a + b = 2 →
    ‖∫ z, e j z ^ a * conj (e j z) ^ b ∂μ j‖ ≤ V j
  fourth_bound : ∀ j a b, a + b = 4 →
    ‖∫ z, e j z ^ a * conj (e j z) ^ b ∂μ j‖ ≤ k j * V j ^ 2

theorem rowFourFactor_integral_eq_one (μ : ι → Measure ℂ) [∀ j, IsProbabilityMeasure (μ j)]
    (e : ι → ℂ → ℂ) (v : Fin 4 → ι) (j : ι) (hm : quadrupleMultiplicity v j = 0) :
    (∫ z, rowFourFactor e v j z ∂μ j) = 1 := by
  have hh := row_counts_sum v j
  have ha : rowFirstCount v j = 0 := by omega
  have hb : rowSecondCount v j = 0 := by omega
  simp_rw [rowFourFactor_eq_mixed, ha, hb]
  simp

theorem RowFourthControls.rowFourValue_integrable
    {μ : ι → Measure ℂ} [∀ j, IsProbabilityMeasure (μ j)]
    {e : ι → ℂ → ℂ} {diag : ι} {V k : ι → ℝ}
    (H : RowFourthControls μ e diag V k) (v : Fin 4 → ι) :
    Integrable (rowFourValue e v) (Measure.pi μ) :=
  EllipticLaw.Section4.rowFourValue_integrable μ e v
    (fun j => H.mixed_integrable j (rowFirstCount v j) (rowSecondCount v j))

theorem RowFourthControls.non_even_row_integral_zero
    {μ : ι → Measure ℂ} [∀ j, IsProbabilityMeasure (μ j)]
    {e : ι → ℂ → ℂ} {diag : ι} {V k : ι → ℝ}
    (H : RowFourthControls μ e diag V k) (v : Fin 4 → ι) (hv : ¬ EvenQuadrupleRow v) :
    (∫ x, rowFourValue e v x ∂Measure.pi μ) = 0 := by
  rw [rowFourValue_integral]
  obtain ⟨j, hji, hj⟩ := non_even_row_has_off_diagonal_odd v diag hv
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp_rw [rowFourFactor_eq_mixed]
  apply H.odd_zero j hji
  rw [row_counts_sum]
  exact odd_quadrupleMultiplicity_cases v j hj

theorem RowFourthControls.even_row_integral_bound
    {μ : ι → Measure ℂ} [∀ j, IsProbabilityMeasure (μ j)]
    {e : ι → ℂ → ℂ} {diag : ι} {V k : ι → ℝ}
    (H : RowFourthControls μ e diag V k) (v : Fin 4 → ι) (hv : EvenQuadrupleRow v) :
    ‖∫ x, rowFourValue e v x ∂Measure.pi μ‖ ≤
      if v 0 = otherHalfRow v then k (v 0) * V (v 0) ^ 2 else V (v 0) * V (otherHalfRow v) := by
  classical
  let u := v 0
  let w := otherHalfRow v
  rw [rowFourValue_integral]
  by_cases huw : u = w
  · rw [if_pos huw]
    have huw' : v 0 = otherHalfRow v := huw
    have hOther (j : ι) (hj : j ≠ u) : (∫ z, rowFourFactor e v j z ∂μ j) = 1 := by
      apply rowFourFactor_integral_eq_one
      rw [even_quadruple_row_half_count v hv]
      simp only [show v 0 ≠ j from Ne.symm hj, show otherHalfRow v ≠ j from fun he => hj (huw.trans he).symm,
        ite_false, mul_zero, add_zero]
    rw [Finset.prod_eq_single u (fun j _ hj => hOther j hj) (by simp)]
    simp_rw [rowFourFactor_eq_mixed]
    apply H.fourth_bound
    rw [row_counts_sum, even_quadruple_row_half_count v hv]
    simp [u, w, ← huw']
  · rw [if_neg huw]
    have huw' : v 0 ≠ otherHalfRow v := huw
    have hOther (j : ι) (hj : j ≠ u ∧ j ≠ w) : (∫ z, rowFourFactor e v j z ∂μ j) = 1 := by
      apply rowFourFactor_integral_eq_one
      rw [even_quadruple_row_half_count v hv]
      simp only [show v 0 ≠ j from Ne.symm hj.1, show otherHalfRow v ≠ j from Ne.symm hj.2,
        ite_false, mul_zero, add_zero]
    rw [Finset.prod_eq_mul_of_mem u w (Finset.mem_univ _) (Finset.mem_univ _) huw (fun j _ hj => hOther j hj), norm_mul]
    have hDegree (j : ι) (hj : j = u ∨ j = w) : rowFirstCount v j + rowSecondCount v j = 2 := by
      rw [row_counts_sum, even_quadruple_row_half_count v hv]
      rcases hj with rfl | rfl
      · simp [u, w, huw', Ne.symm huw']
      · simp [u, w, huw', Ne.symm huw']
    have hu : ‖∫ z, rowFourFactor e v u z ∂μ u‖ ≤ V u := by
      simp_rw [rowFourFactor_eq_mixed]
      exact H.second_bound u _ _ (hDegree u (Or.inl rfl))
    have hw : ‖∫ z, rowFourFactor e v w z ∂μ w‖ ≤ V w := by
      simp_rw [rowFourFactor_eq_mixed]
      exact H.second_bound w _ _ (hDegree w (Or.inr rfl))
    exact mul_le_mul hu hw (norm_nonneg _) (H.variance_nonneg u)

end EllipticLaw.Section4
