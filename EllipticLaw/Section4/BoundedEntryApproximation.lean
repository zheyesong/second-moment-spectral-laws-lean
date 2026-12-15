module

public import EllipticLaw.Section4.NormalizedSmoothedCoupling
public import EllipticLaw.Section4.ThirdMultiplierCoupling
public import EllipticLaw.Section4.ThirdMultiplierRegularity

/-! # The concrete entry-law approximation of Lemma 2.3 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def boundedEntryApproximation (L : CenteredUnitLaw) (m : ℕ) : CenteredUnitLaw :=
  thirdCancelledEntryLaw (normalizedSmoothedEntryLaw L m) m

def boundedEntryApproximationCoupling (L : CenteredUnitLaw) (m : ℕ) : EntryCoupling L (boundedEntryApproximation L m) :=
  thirdMultiplierCoupling (normalizedSmoothedEntryCoupling L m) m

theorem boundedEntryApproximation_meanSquare_tendsto_zero (L : CenteredUnitLaw) :
    Tendsto (fun m => (boundedEntryApproximationCoupling L m).meanSquare) atTop (nhds 0) :=
  thirdMultiplierCoupling_meanSquare_tendsto_zero L (normalizedSmoothedEntryLaw L)
    (normalizedSmoothedEntryCoupling L) (normalizedSmoothedEntryCoupling_meanSquare_tendsto_zero L)

theorem boundedEntryApproximation_bounded (L : CenteredUnitLaw) (m : ℕ) :
    ∃ B : ℝ, ∀ᵐ z ∂(boundedEntryApproximation L m).law, ‖z‖ ≤ B := by
  obtain ⟨B, hB⟩ := normalizedSmoothedEntryLaw_bounded L m
  exact ⟨_, thirdMultiplierAction_norm_bound _ hB m⟩

theorem boundedEntryApproximation_boundedDensity (L : CenteredUnitLaw) (m : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ (boundedEntryApproximation L m).law ≤ D • (volume : Measure ℂ) := by
  obtain ⟨D, hDfin, hD⟩ := normalizedSmoothedEntryLaw_boundedDensity L m
  exact ⟨4 * D, ENNReal.mul_ne_top (by finiteness) hDfin, thirdMultiplierAction_density_bound _ hD m⟩

theorem boundedEntryApproximation_mixedThird (L : CenteredUnitLaw) (m a b : ℕ) (hab : a + b = 3) :
    Integrable (fun z : ℂ => z ^ a * conj z ^ b) (boundedEntryApproximation L m).law ∧
      (∫ z : ℂ, z ^ a * conj z ^ b ∂(boundedEntryApproximation L m).law) = 0 := by
  obtain ⟨B, hB⟩ := normalizedSmoothedEntryLaw_bounded L m
  exact thirdMultiplierAction_mixedThird _ hB m a b hab

theorem boundedEntryApproximation_eventually_concentration (L : CenteredUnitLaw) :
    ∀ᶠ m in atTop, ∀ r : ℝ, 0 ≤ r →
      concentrationFunction (boundedEntryApproximation L m).law r ≤ 2 * concentrationFunction L.law (4 * r) := by
  filter_upwards [normalizedSmoothedEntryLaw_eventually_concentration L] with m hm
  intro r hr
  calc
    _ ≤ concentrationFunction (normalizedSmoothedEntryLaw L m).law (2 * r) :=
      thirdMultiplierAction_concentration _ m hr
    _ ≤ 2 * concentrationFunction L.law (2 * (2 * r)) := hm _ (by positivity)
    _ = _ := by congr 1; ring

theorem exists_bounded_entry_approximation (L : CenteredUnitLaw) :
    ∃ (M : ℕ → CenteredUnitLaw) (C : ∀ m, EntryCoupling L (M m)),
      Tendsto (fun m => (C m).meanSquare) atTop (nhds 0) ∧
      (∀ m, ∃ B : ℝ, ∀ᵐ z ∂(M m).law, ‖z‖ ≤ B) ∧
      (∀ m, ∃ D : ℝ≥0∞, D ≠ ∞ ∧ (M m).law ≤ D • (volume : Measure ℂ)) ∧
      (∀ m a b : ℕ, a + b = 3 → Integrable (fun z : ℂ => z ^ a * conj z ^ b) (M m).law ∧
        (∫ z : ℂ, z ^ a * conj z ^ b ∂(M m).law) = 0) ∧
      (∀ᶠ m in atTop, ∀ r : ℝ, 0 ≤ r → concentrationFunction (M m).law r ≤ 2 * concentrationFunction L.law (4 * r)) :=
  ⟨boundedEntryApproximation L, boundedEntryApproximationCoupling L,
    boundedEntryApproximation_meanSquare_tendsto_zero L, boundedEntryApproximation_bounded L,
    boundedEntryApproximation_boundedDensity L, boundedEntryApproximation_mixedThird L,
    boundedEntryApproximation_eventually_concentration L⟩

end EllipticLaw.Section4
