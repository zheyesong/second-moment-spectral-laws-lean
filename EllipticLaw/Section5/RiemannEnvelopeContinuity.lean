module

public import EllipticLaw.Section5.UniformDarbouxSums

/-! # Darboux-integrable bounded envelopes are continuous almost everywhere -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem uniformDarbouxIntegrable_ae_continuous (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hbB : ∀ x, b x ≤ B) (hD : UniformDarbouxIntegrable b) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x := by
  let μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let l : ℕ → ℝ → ℝ := fun n => unitGridStep n (lowerDarbouxValue b n)
  let u : ℕ → ℝ → ℝ := fun n => unitGridStep n (upperDarbouxValue b n)
  have hNonneg (n : ℕ) (x : ℝ) : l n x ≤ u n x :=
    (darboux_cell_bounds b hb hbB n (unitGridIndex n x)).2.1
  have hInt (n : ℕ) : Integrable (fun x => u n x - l n x) μ := by
    apply (integrable_const B).mono'
      (((unitGridStep_measurable n _).aestronglyMeasurable).sub
        ((unitGridStep_measurable n _).aestronglyMeasurable))
    exact ae_of_all _ (fun x => by
      change ‖u n x - l n x‖ ≤ B
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hNonneg n x))]
      have hBounds := darboux_cell_bounds b hb hbB n (unitGridIndex n x)
      change upperDarbouxValue b n (unitGridIndex n x) - lowerDarbouxValue b n (unitGridIndex n x) ≤ B
      linarith [hBounds.1, hBounds.2.2])
  have hMean : Tendsto (fun n => ∫ x, u n x - l n x ∂μ) atTop (nhds 0) := by
    change Tendsto (fun n => ∫ x in Ico (0 : ℝ) 1,
      unitGridStep n (fun i => upperDarbouxValue b n i - lowerDarbouxValue b n i) x) atTop (nhds 0)
    simpa only [unitGridStep_integral, UniformDarbouxIntegrable] using hD
  have hCont : ∀ᵐ x ∂μ, ∀ n, ContinuousAt (l n) x ∧ ContinuousAt (u n) x := by
    apply ae_all_iff.mpr
    intro n
    exact (unitGridStep_ae_continuous n _).and (unitGridStep_ae_continuous n _)
  have hBounds : ∀ᵐ x ∂μ, ∀ n, ∀ᶠ y in nhds x, l n y ≤ b y ∧ b y ≤ u n y := by
    have hNe : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem measurableSet_Ico, hNe] with x hx hne
    intro n
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hx.1 hne.symm) hx.2] with y hy
    exact darboux_step_sandwich b hb hbB n ⟨hy.1.le, hy.2⟩
  exact ae_continuous_of_darboux_brackets b l u hNonneg hInt hMean hCont hBounds

end EllipticLaw.Section5
