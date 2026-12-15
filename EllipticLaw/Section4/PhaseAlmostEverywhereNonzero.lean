module

public import EllipticLaw.Section4.PhaseLogMeasurability
public import EllipticLaw.Section4.ZeroMeasure

/-! # Almost-everywhere nonvanishing by monicity and Fubini

This argument needs no anti-concentration hypothesis on the random matrix.
For each fixed matrix there are only finitely many exceptional spectral points.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem ae_phasePolynomial_eval_ne_zero {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (w : PermutationPhases ι) (a : ι → ℂ) {X : Ω → Matrix ι ι ℂ} (hX : Measurable X) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ x ∂μ, (phasePolynomial w a (X x)).eval z ≠ 0 := by
  have hm : Measurable (fun p : Ω × ℂ => (phasePolynomial w a (X p.1)).eval p.2) :=
    (phasePolynomial_eval_joint_continuous w a).measurable.comp
      ((hX.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {p : Ω × ℂ | (phasePolynomial w a (X p.1)).eval p.2 ≠ 0} :=
    hm (show MeasurableSet {z : ℂ | z ≠ 0} by measurability)
  apply (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℂ))
    (p := fun x z => (phasePolynomial w a (X x)).eval z ≠ 0) hs).mp
  exact ae_of_all μ (fun x => ae_phasePolynomial_ne_zero w a (X x))

theorem ae_randomPolynomialValue_ne_zero (L : CenteredUnitLaw) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ x ∂sampleMeasure L ι,
      randomPolynomialValue w S a z x ≠ 0 :=
  ae_phasePolynomial_eval_ne_zero (sampleMeasure L ι) w a (randomMatrix_continuous S).measurable

end EllipticLaw.Section4
