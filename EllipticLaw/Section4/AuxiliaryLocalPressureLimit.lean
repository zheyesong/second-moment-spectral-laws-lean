module

public import EllipticLaw.Section4.BoundedLocalPressureLimit
public import EllipticLaw.Section4.BoundedDensityDini

/-! # The uniform pressure comparison for every concrete auxiliary law -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem approximation_uniform_local_pressure_small (L : CenteredUnitLaw) (m : ℕ)
    (S : GeneralProfileSequence) (r c : (n : ℕ) → Fin (n + 1) → ℝ)
    (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    {M : ℝ} (hM : 0 < M)
    (hrow : ∀ n i, ∑ j, rescaleProfile (S.S n) (r n) (c n) i j ≤ M)
    (hcol : ∀ n j, ∑ i, rescaleProfile (S.S n) (r n) (c n) i j ≤ M)
    (hDiff : VanishingMaxEntry (S.rescale r c))
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n))))
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ (w : PermutationPhases (Fin (n + 1))) (a : Fin (n + 1) → ℂ),
      Integrable (phaseLogPressureError w (S.S n) a)
        ((sampleMeasure (boundedEntryApproximation L m) (Fin (n + 1))).prod ((volume : Measure ℂ).restrict E)) ∧
      0 ≤ localLogPressureError (boundedEntryApproximation L m) w (S.S n) a E ∧
      localLogPressureError (boundedEntryApproximation L m) w (S.S n) a E < η := by
  obtain ⟨D, hDfin, hD⟩ := boundedEntryApproximation_boundedDensity L m
  obtain ⟨R, hR⟩ := boundedEntryApproximation_bounded L m
  apply bounded_uniform_local_pressure_small (boundedEntryApproximation L m)
    (mul_nonneg ENNReal.toReal_nonneg Real.pi_pos.le) (by norm_num : (0 : ℝ) < 2)
    (boundedDensity_complex_powerSmallBall _ hDfin hD) hR
    (fun a d had => (boundedEntryApproximation_mixedThird L m a d had).2)
    S r c hr hc hM hrow hcol hDiff hCost E

end EllipticLaw.Section4
