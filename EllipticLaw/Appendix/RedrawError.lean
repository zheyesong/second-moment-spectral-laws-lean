module

public import EllipticLaw.Appendix.RedrawCoupling

/-! # Appendix A.5: mean-square error under truncation and redraw -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

theorem memLp_cond_of_memLp {F : Type*} [NormedAddCommGroup F]
    (μ : Measure Ω) (E : Set Ω) (hpos : μ E ≠ 0)
    {f : Ω → F} (hf : MemLp f 2 μ) : MemLp f 2 (cond μ E) :=
  (hf.restrict E).smul_measure (ENNReal.inv_ne_top.mpr hpos)

theorem memLp_redraw_observable (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => f (redrawState E ω)) 2 (redrawCoupling μ E) :=
  (memLp_cond_of_memLp μ E hpos hf).comp_measurePreserving (redrawState_measurePreserving μ E hE hpos)

theorem memLp_redraw_error (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun ω : Ω × Ω => f ω.1 - f (redrawState E ω)) 2 (redrawCoupling μ E) := by
  have := cond_isProbabilityMeasure (μ := μ) hpos
  have h₁ := hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := cond μ E))
  have h₂ := (memLp_cond_of_memLp μ E hpos hf).comp_measurePreserving
    (show MeasurePreserving (redrawState E) (redrawCoupling μ E) (cond μ E) from
      ⟨measurable_redrawState E hE, redrawState_map μ E hE hpos⟩)
  exact h₁.sub h₂

/-- The three observables `U`, `V`, and `UV` use this same bound separately. -/
theorem redraw_mean_square_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (∫ ω : Ω × Ω, ‖f ω.1 - f (redrawState E ω)‖ ^ 2 ∂redrawCoupling μ E) ≤
      2 * (∫ x in Eᶜ, ‖f x‖ ^ 2 ∂μ) +
        2 * μ.real Eᶜ * (∫ y, ‖f y‖ ^ 2 ∂cond μ E) := by
  classical
  have := cond_isProbabilityMeasure (μ := μ) hpos
  let A := Eᶜ.indicator (fun x => ‖f x‖ ^ 2)
  let B := Eᶜ.indicator (fun _ : Ω => (1 : ℝ))
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hcond := memLp_cond_of_memLp μ E hpos hf
  have hsqcond := (memLp_two_iff_integrable_sq_norm hcond.aestronglyMeasurable).mp hcond
  have hA : Integrable A μ := hsq.indicator hE.compl
  have hB : Integrable B μ := (integrable_const (1 : ℝ)).indicator hE.compl
  have hupper : Integrable (fun ω : Ω × Ω => 2 * A ω.1 + 2 * (B ω.1 * ‖f ω.2‖ ^ 2))
      (redrawCoupling μ E) := ((hA.comp_fst (cond μ E)).const_mul 2).add
        ((hB.mul_prod hsqcond).const_mul 2)
  have herr := memLp_redraw_error μ E hE hpos hf
  have hi := (memLp_two_iff_integrable_sq_norm herr.aestronglyMeasurable).mp herr
  have hp (ω : Ω × Ω) : ‖f ω.1 - f (redrawState E ω)‖ ^ 2 ≤
      2 * A ω.1 + 2 * (B ω.1 * ‖f ω.2‖ ^ 2) := by
    by_cases hx : ω.1 ∈ E
    · simp [redrawState, A, B, hx]
    · simpa [redrawState, A, B, hx] using norm_sub_sq_bound (f ω.1) (f ω.2)
  apply (integral_mono hi hupper hp).trans_eq
  unfold redrawCoupling
  rw [integral_add ((hA.comp_fst (cond μ E)).const_mul 2) ((hB.mul_prod hsqcond).const_mul 2),
    integral_const_mul, integral_const_mul]
  change 2 * (∫ ω : Ω × Ω, A ω.1 ∂μ.prod (cond μ E)) +
    2 * (∫ ω : Ω × Ω, B ω.1 * ‖f ω.2‖ ^ 2 ∂μ.prod (cond μ E)) = _
  rw [integral_prod_mul (μ := μ) (ν := cond μ E) B (fun y => ‖f y‖ ^ 2)]
  have hAfst : (∫ ω : Ω × Ω, A ω.1 ∂μ.prod (cond μ E)) = ∫ x, A x ∂μ := by
    simpa only [probReal_univ, one_smul] using integral_fun_fst (μ := μ) (ν := cond μ E) A
  rw [hAfst]
  dsimp [A, B]
  rw [integral_indicator hE.compl, integral_indicator_const (1 : ℝ) hE.compl]
  simp only [smul_eq_mul, mul_one]
  ring

end EllipticLaw
