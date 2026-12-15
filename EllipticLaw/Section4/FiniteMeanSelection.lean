module

public import EllipticLaw.Section4.LocalLogPressureError

/-! # Choosing one integrable sample with error below a strict mean bound -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem exists_ae_property_lt_of_integral_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ)
    (P : Ω → Prop) (hP : ∀ᵐ x ∂μ, P x) {ε : ℝ} (hε : (∫ x, f x ∂μ) < ε) :
    ∃ x, P x ∧ f x < ε := by
  by_contra! h
  have hAE : ∀ᵐ x ∂μ, ε ≤ f x := hP.mono (fun x hx => h x hx)
  have hi := integral_mono_ae (integrable_const ε) hf hAE
  simp only [integral_const, probReal_univ, one_smul] at hi
  linarith

theorem exists_sample_local_pressure_error_lt (L : CenteredUnitLaw)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] {ε : ℝ}
    (hI : Integrable (phaseLogPressureError w S a)
      ((sampleMeasure L ι).prod ((volume : Measure ℂ).restrict E)))
    (hε : localLogPressureError L w S a E < ε) :
    ∃ x : SampleSpace ι, IntegrableOn (fun z => phaseLogPressureError w S a (x,z)) E ∧
      (∫ z in E, phaseLogPressureError w S a (x,z)) < ε := by
  exact exists_ae_property_lt_of_integral_lt (sampleMeasure L ι)
    (fun x => ∫ z in E, phaseLogPressureError w S a (x,z)) hI.integral_prod_left
    (fun x => Integrable (fun z => phaseLogPressureError w S a (x,z))
      ((volume : Measure ℂ).restrict E)) hI.prod_right_ae hε

end EllipticLaw.Section4
