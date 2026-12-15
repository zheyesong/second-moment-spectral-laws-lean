module

public import EllipticLaw.Section5.UnitGridIntegral
public import EllipticLaw.Section5.PeriodicEnvelopeSampling

/-! # Bounded almost-everywhere continuous functions have the expected grid integrals

This is the Lebesgue-criterion form needed for Riemann-integrable envelopes.
No measurability of the original function is added: it follows from the grid limits.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem ae_continuous_grid_quadrature (f : ℝ → ℝ) {B : ℝ}
    (hBound : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt f x) :
    IntegrableOn f (Ico (0 : ℝ) 1) ∧
      Tendsto (fun n => (∑ i : Fin (n + 1), f (i.val / (n + 1 : ℝ))) / (n + 1 : ℝ))
        atTop (nhds (∫ x in Ico (0 : ℝ) 1, f x)) := by
  let μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let F : ℕ → ℝ → ℝ := fun n => unitGridStep n (fun i => f (i.val / (n + 1 : ℝ)))
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (unitGridStep_measurable n _).aestronglyMeasurable
  have hLimit : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (nhds (f x)) := by
    filter_upwards [hCont, ae_restrict_mem measurableSet_Ico] with x hc hx
    exact unitGridStep_at_continuity f hx hc
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop hMeas hLimit
  have hBnd (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ B := by
    rw [Real.norm_eq_abs]
    apply hBound
    exact cycle_sample_point_bounds n (unitGridIndex n x)
  have hfBnd : ∀ᵐ x ∂μ, ‖f x‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact hBound x ⟨hx.1, hx.2.le⟩
  have hfi : Integrable f μ := (integrable_const B).mono' hf hfBnd
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => B) hMeas
    (integrable_const _) (fun n => Eventually.of_forall (hBnd n)) hLimit
  refine ⟨hfi, ?_⟩
  simpa only [F, μ, unitGridStep_integral] using hInt

end EllipticLaw.Section5
