module

public import EllipticLaw.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Appendix A.5: keep the sample inside the truncation set and redraw outside

The second component is independently drawn from the conditional law on the
truncation set. The redraw map has exactly that conditional law, while the
original component retains its original law.
-/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

def redrawState (E : Set Ω) (ω : Ω × Ω) : Ω := by
  classical
  exact if ω.1 ∈ E then ω.1 else ω.2

def redrawCoupling (μ : Measure Ω) (E : Set Ω) : Measure (Ω × Ω) := μ.prod (cond μ E)

theorem measurable_redrawState (E : Set Ω) (hE : MeasurableSet E) : Measurable (redrawState E) := by
  classical
  exact measurable_fst.piecewise (hE.preimage measurable_fst) measurable_snd

omit [MeasurableSpace Ω] in
theorem redrawState_preimage (E T : Set Ω) :
    redrawState E ⁻¹' T = ((E ∩ T) ×ˢ Set.univ) ∪ (Eᶜ ×ˢ T) := by
  classical
  ext ω
  by_cases h : ω.1 ∈ E <;> simp [redrawState, h]

omit [MeasurableSpace Ω] in
theorem redrawState_preimage_disjoint (E T : Set Ω) :
    Disjoint ((E ∩ T) ×ˢ (Set.univ : Set Ω)) (Eᶜ ×ˢ T) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  exact h₂.1 h₁.1.1

theorem cond_mass_factor (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) (T : Set Ω) :
    μ E * (cond μ E) T = μ (E ∩ T) := by
  rw [cond_apply hE, ← mul_assoc, ENNReal.mul_inv_cancel hpos (measure_ne_top μ E), one_mul]

theorem redrawState_map (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) :
    Measure.map (redrawState E) (redrawCoupling μ E) = cond μ E := by
  have := cond_isProbabilityMeasure (μ := μ) hpos
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply (measurable_redrawState E hE) hT, redrawState_preimage,
    redrawCoupling, measure_union (redrawState_preimage_disjoint E T) (hE.compl.prod hT),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  rw [← cond_mass_factor μ E hE hpos T, ← add_mul]
  rw [measure_add_measure_compl hE, measure_univ, one_mul]

theorem redrawCoupling_original_map (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hpos : μ E ≠ 0) : Measure.map Prod.fst (redrawCoupling μ E) = μ := by
  have := cond_isProbabilityMeasure (μ := μ) hpos
  exact (measurePreserving_fst (μ := μ) (ν := cond μ E)).map_eq

theorem redrawState_measurePreserving (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) :
    MeasurePreserving (redrawState E) (redrawCoupling μ E) (cond μ E) :=
  ⟨measurable_redrawState E hE, redrawState_map μ E hE hpos⟩

theorem integral_redraw_observable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E) (hpos : μ E ≠ 0)
    (f : Ω → F) (hf : AEStronglyMeasurable f (cond μ E)) :
    (∫ ω, f (redrawState E ω) ∂redrawCoupling μ E) = ∫ x, f x ∂cond μ E := by
  have hmap := redrawState_map μ E hE hpos
  rw [← hmap] at hf ⊢
  exact (integral_map (measurable_redrawState E hE).aemeasurable hf).symm

theorem integrable_cond_of_integrable (μ : Measure Ω) (E : Set Ω) (hpos : μ E ≠ 0)
    {f : Ω → ℝ} (hf : Integrable f μ) : Integrable f (cond μ E) := by
  exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos)

theorem integral_cond (μ : Measure Ω) (E : Set Ω) (f : Ω → ℝ) :
    (∫ x, f x ∂cond μ E) = (μ.real E)⁻¹ * ∫ x in E, f x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure]
  simp only [ENNReal.toReal_inv, Measure.real, smul_eq_mul]

theorem integral_cond_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Ω) (E : Set Ω) (f : Ω → F) :
    (∫ x, f x ∂cond μ E) = (μ.real E)⁻¹ • ∫ x in E, f x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure]
  simp only [ENNReal.toReal_inv, Measure.real]

theorem norm_sub_sq_bound (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]

end EllipticLaw
