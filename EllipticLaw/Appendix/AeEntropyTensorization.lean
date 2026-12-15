module

public import EllipticLaw.Appendix.ConditionalEntropyBounds

/-! # Entropy tensorization with an almost-everywhere bound -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem functionalEntropy_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (h : f =ᵐ[μ] g) :
    functionalEntropy μ f = functionalEntropy μ g := by
  unfold functionalEntropy
  rw [integral_congr_ae h]
  congr 1
  exact integral_congr_ae (h.mono (fun x hx => by simp only [hx]))

theorem conditionalEntropy_congr_ae {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [SFinite ν] {G H : Ω × Ξ → ℝ}
    (h : G =ᵐ[μ.prod ν] H) :
    (fun x => functionalEntropy ν (fun y => G (x, y))) =ᵐ[μ]
      (fun x => functionalEntropy ν (fun y => H (x, y))) := by
  filter_upwards [ae_ae_of_ae_prod h] with x hx
  exact functionalEntropy_congr_ae hx

theorem entropy_tensorization_two_ae_bounded {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ p, 0 ≤ G p) (hhi : ∀ᵐ p ∂μ.prod ν, G p ≤ B) :
    functionalEntropy (μ.prod ν) G ≤
      (∫ x, functionalEntropy ν (fun y => G (x, y)) ∂μ) +
        ∫ y, functionalEntropy μ (fun x => G (x, y)) ∂ν := by
  let H : Ω × Ξ → ℝ := fun p => min (G p) B
  have hHm : Measurable H := hG.min measurable_const
  have hH0 : ∀ p, 0 ≤ H p := fun p => le_min (hlo p) hB
  have hHB : ∀ p, H p ≤ B := fun _ => min_le_right _ _
  have heq : G =ᵐ[μ.prod ν] H := hhi.mono (fun p hp => (min_eq_left hp).symm)
  have hswap : (fun p : Ξ × Ω => G p.swap) =ᵐ[ν.prod μ] (fun p => H p.swap) :=
    (measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp heq
  have hh := entropy_tensorization_two_nonnegative μ ν hHm hB hH0 hHB
  have hcond2 : (fun y => functionalEntropy μ (fun x => G (x, y))) =ᵐ[ν]
      (fun y => functionalEntropy μ (fun x => H (x, y))) := by
    simpa only [Prod.swap_prod_mk] using! conditionalEntropy_congr_ae hswap
  rw [← functionalEntropy_congr_ae heq,
    ← integral_congr_ae (conditionalEntropy_congr_ae heq),
    ← integral_congr_ae hcond2] at hh
  exact hh

theorem conditionalEntropy_integrable_ae_bounded {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ p, 0 ≤ G p) (hhi : ∀ᵐ p ∂μ.prod ν, G p ≤ B) :
    Integrable (fun x => functionalEntropy ν (fun y => G (x, y))) μ := by
  let H : Ω × Ξ → ℝ := fun p => min (G p) B
  have hHm : Measurable H := hG.min measurable_const
  have hH0 : ∀ p, 0 ≤ H p := fun p => le_min (hlo p) hB
  have hHB : ∀ p, H p ≤ B := fun _ => min_le_right _ _
  have heq : G =ᵐ[μ.prod ν] H := hhi.mono (fun p hp => (min_eq_left hp).symm)
  exact (conditionalEntropy_integrable μ ν hHm hB hH0 hHB).congr
    (conditionalEntropy_congr_ae heq).symm

end EllipticLaw
