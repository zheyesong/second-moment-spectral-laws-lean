module

public import EllipticLaw.Appendix.FiberMeasureBounds

/-! # Real-valued product probabilities as integrals of section probabilities -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem product_real_fiber_integrable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (Ω × Ξ)} (hS : MeasurableSet S) :
    Integrable (fun y => μ.real {x | (x,y) ∈ S}) ν := by
  have hI : Integrable (S.indicator (fun _ => (1:ℝ))) (μ.prod ν) := (integrable_const 1).indicator hS
  have he : ∀ y, (∫ x, S.indicator (fun _ => (1:ℝ)) (x,y) ∂μ) = μ.real {x | (x,y) ∈ S} := by
    intro y
    have hf : (fun x => S.indicator (fun _ => (1:ℝ)) (x,y)) =
        {x | (x,y) ∈ S}.indicator (fun _ => (1:ℝ)) := rfl
    rw [hf]
    have hsec : MeasurableSet {x : Ω | (x,y) ∈ S} := hS.preimage (measurable_id.prodMk measurable_const)
    simpa only [Pi.one_apply] using! integral_indicator_one (μ := μ) hsec
  exact hI.integral_prod_right.congr (ae_of_all _ he)

theorem product_real_fiber_identity {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (Ω × Ξ)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real {x | (x,y) ∈ S} ∂ν := by
  have hI : Integrable (S.indicator (fun _ => (1:ℝ))) (μ.prod ν) := (integrable_const 1).indicator hS
  calc
    _ = ∫ p, S.indicator (fun _ => (1:ℝ)) p ∂(μ.prod ν) := by
      simpa only [Pi.one_apply] using! (integral_indicator_one (μ := μ.prod ν) hS).symm
    _ = ∫ y, ∫ x, S.indicator (fun _ => (1:ℝ)) (x,y) ∂μ ∂ν := integral_prod_symm _ hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hf : (fun x => S.indicator (fun _ => (1:ℝ)) (x,y)) =
          {x | (x,y) ∈ S}.indicator (fun _ => (1:ℝ)) := rfl
      rw [hf]
      have hsec : MeasurableSet {x : Ω | (x,y) ∈ S} := hS.preimage (measurable_id.prodMk measurable_const)
      simpa only [Pi.one_apply] using! integral_indicator_one (μ := μ) hsec

theorem product_real_fiber_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (Ω × Ξ)} (hS : MeasurableSet S) {g : Ξ → ℝ} (hg : Integrable g ν)
    (hf : ∀ᵐ y ∂ν, μ.real {x | (x,y) ∈ S} ≤ g y) :
    (μ.prod ν).real S ≤ ∫ y, g y ∂ν := by
  rw [product_real_fiber_identity μ ν hS]
  exact integral_mono_ae (product_real_fiber_integrable μ ν hS) hg hf

end EllipticLaw
