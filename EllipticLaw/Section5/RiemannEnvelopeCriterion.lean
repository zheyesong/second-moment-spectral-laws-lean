module

public import EllipticLaw.Section5.RiemannEnvelopeContinuity
public import EllipticLaw.Section5.DarbouxGapAtContinuity

/-! # The Lebesgue criterion for the bounded-envelope Darboux predicate -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem uniformDarbouxIntegrable_of_ae_continuous (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x) :
    UniformDarbouxIntegrable b := by
  let μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let F : ℕ → ℝ → ℝ := fun n => unitGridStep n
    (fun i => upperDarbouxValue b n i - lowerDarbouxValue b n i)
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (unitGridStep_measurable n _).aestronglyMeasurable
  have hBound (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ B := by
    have hBounds := darboux_cell_bounds b hb hbB n (unitGridIndex n x)
    change ‖upperDarbouxValue b n (unitGridIndex n x) - lowerDarbouxValue b n (unitGridIndex n x)‖ ≤ B
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hBounds.2.1)]
    linarith [hBounds.1, hBounds.2.2]
  have hLimit : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (nhds (0 : ℝ)) := by
    filter_upwards [hCont, ae_restrict_mem measurableSet_Ico] with x hc hx
    exact darboux_gap_at_continuity b hb hbB hx hc
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => B) hMeas
    (integrable_const _) (fun n => ae_of_all _ (hBound n)) hLimit
  simpa only [F, μ, unitGridStep_integral, integral_zero, UniformDarbouxIntegrable] using hInt

theorem uniformDarbouxIntegrable_iff_ae_continuous (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hbB : ∀ x, b x ≤ B) :
    UniformDarbouxIntegrable b ↔
      ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x :=
  ⟨uniformDarbouxIntegrable_ae_continuous b hb hbB,
    uniformDarbouxIntegrable_of_ae_continuous b hb hbB⟩

end EllipticLaw.Section5
