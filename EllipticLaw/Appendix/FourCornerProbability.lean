module

public import EllipticLaw.Appendix.FourCornerCauchySchwarz

/-! # Appendix A.3: the fourth power of a sublevel probability and four corners -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def fourCornerEvent {Y Z : Type*} (S : Set (Y × Z)) : Set ((Y × Y) × (Z × Z)) :=
  {p | (p.1.1, p.2.1) ∈ S ∧ (p.1.2, p.2.1) ∈ S ∧
    (p.1.1, p.2.2) ∈ S ∧ (p.1.2, p.2.2) ∈ S}

theorem fourCornerEvent_measurable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {S : Set (Y × Z)} (hS : MeasurableSet S) : MeasurableSet (fourCornerEvent S) := by
  unfold fourCornerEvent
  exact (hS.preimage (show Measurable (fun p : (Y × Y) × (Z × Z) => (p.1.1, p.2.1)) by fun_prop)).inter
    ((hS.preimage (show Measurable (fun p : (Y × Y) × (Z × Z) => (p.1.2, p.2.1)) by fun_prop)).inter
      ((hS.preimage (show Measurable (fun p : (Y × Y) × (Z × Z) => (p.1.1, p.2.2)) by fun_prop)).inter
        (hS.preimage (show Measurable (fun p : (Y × Y) × (Z × Z) => (p.1.2, p.2.2)) by fun_prop))))

theorem fourCorner_indicator (Y Z : Type*) (S : Set (Y × Z)) (p : (Y × Y) × (Z × Z)) :
    (S.indicator (fun _ => (1 : ℝ)) (p.1.1, p.2.1) * S.indicator (fun _ => (1 : ℝ)) (p.1.2, p.2.1)) *
      (S.indicator (fun _ => (1 : ℝ)) (p.1.1, p.2.2) * S.indicator (fun _ => (1 : ℝ)) (p.1.2, p.2.2)) =
    (fourCornerEvent S).indicator (fun _ => (1 : ℝ)) p := by
  classical
  by_cases h1 : (p.1.1, p.2.1) ∈ S <;> by_cases h2 : (p.1.2, p.2.1) ∈ S <;>
    by_cases h3 : (p.1.1, p.2.2) ∈ S <;> by_cases h4 : (p.1.2, p.2.2) ∈ S <;>
    simp [fourCornerEvent, h1, h2, h3, h4]

theorem four_corner_probability_bound {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (Y × Z)} (hS : MeasurableSet S) :
    ((μ.prod ν).real S) ^ 4 ≤ ((μ.prod μ).prod (ν.prod ν)).real (fourCornerEvent S) := by
  classical
  let f := S.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hS
  have hfb : ∀ p, ‖f p‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ S <;> simp [f, hp]
  have hh := four_corner_integral_bound μ ν hf hfb
  have hC := fourCornerEvent_measurable hS
  have hcI : Integrable ((fourCornerEvent S).indicator (fun _ => (1 : ℝ)))
      ((μ.prod μ).prod (ν.prod ν)) := (integrable_const 1).indicator hC
  have hEq : (∫ yy : Y × Y, ∫ zz : Z × Z,
      (f (yy.1, zz.1) * f (yy.2, zz.1)) * (f (yy.1, zz.2) * f (yy.2, zz.2)) ∂ν.prod ν ∂μ.prod μ) =
      ((μ.prod μ).prod (ν.prod ν)).real (fourCornerEvent S) := by
    simp_rw [show ∀ yy : Y × Y, ∀ zz : Z × Z,
      (f (yy.1, zz.1) * f (yy.2, zz.1)) * (f (yy.1, zz.2) * f (yy.2, zz.2)) =
        (fourCornerEvent S).indicator (fun _ => (1 : ℝ)) (yy, zz) from
          fun yy zz => fourCorner_indicator Y Z S (yy, zz)]
    rw [← integral_prod _ hcI, integral_indicator hC, setIntegral_const]
    simp
  rw [hEq] at hh
  have hleft : (∫ p, f p ∂μ.prod ν) = (μ.prod ν).real S := by
    dsimp only [f]
    rw [integral_indicator hS, setIntegral_const]
    simp
  rw [hleft] at hh
  exact hh

end EllipticLaw
