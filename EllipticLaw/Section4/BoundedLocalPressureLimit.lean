module

public import EllipticLaw.Section4.LocalLogPressureError
public import EllipticLaw.Section4.PhaseRelativeNonnegative
public import EllipticLaw.Section4.UniformSupremumLimit

/-! # Uniform expected local pressure comparison for a bounded auxiliary law -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem bounded_uniform_local_pressure_small (L : CenteredUnitLaw) {B β R : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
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
        ((sampleMeasure L (Fin (n + 1))).prod ((volume : Measure ℂ).restrict E)) ∧
      0 ≤ localLogPressureError L w (S.S n) a E ∧ localLogPressureError L w (S.S n) a E < η := by
  obtain ⟨K, hK, hFinite⟩ := finite_local_log_pressure_error_bound L hB hβ hEntry hR
  have hRelative := uniform_integrated_relative_fourth_small L hR hThird S r c hr hc hM hrow hcol hDiff hCost E
  let Θ := fun n => PermutationPhases (Fin (n + 1)) × (Fin (n + 1) → ℂ)
  letI : ∀ n, Nonempty (Θ n) := fun n => ⟨(permanentPhases (Fin (n + 1)), fun _ => 0)⟩
  let F := fun n (θ : Θ n) => localRelativeFourthIntegral L θ.1 (S.S n) θ.2 E
  let G := fun n (θ : Θ n) => localLogPressureError L θ.1 (S.S n) θ.2 E
  have hF : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ θ : Θ n, 0 ≤ F n θ ∧ F n θ < η := by
    intro η hη
    filter_upwards [hRelative η hη] with n hn
    intro θ
    exact (hn θ.1 θ.2).2
  have hTail : Tendsto (fun n : ℕ => Real.sqrt (1 / (n + 1 : ℝ))) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  let A := ((volume : Measure ℂ).restrict E).real Set.univ
  have hBound : ∀ᶠ n in atTop, ∀ θ : Θ n, 0 ≤ G n θ ∧
      G n θ ≤ K * (Real.sqrt (A * F n θ) + F n θ + A * Real.sqrt (1 / (n + 1 : ℝ))) := by
    filter_upwards [hRelative 1 zero_lt_one] with n hn
    intro θ
    have hh := hFinite (n := n + 1) (by omega) θ.1 (S.S n) (S.nonneg n) θ.2 E (hn θ.1 θ.2).1
      (ae_restrict_of_ae (phaseRelativeFourthMoment_nonneg_ae L hR θ.1 (S.S n) θ.2 (S.nonneg n)))
    refine ⟨localLogPressureError_nonneg L θ.1 (S.S n) θ.2 E, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using! hh.2
  have hSmall := uniform_small_of_sqrt_comparison F G hF hTail (show 0 ≤ A from measureReal_nonneg) hK.le hBound
  intro η hη
  filter_upwards [hSmall η hη, hRelative 1 zero_lt_one] with n hn hnr
  intro w a
  have hh := hFinite (n := n + 1) (by omega) w (S.S n) (S.nonneg n) a E (hnr w a).1
    (ae_restrict_of_ae (phaseRelativeFourthMoment_nonneg_ae L hR w (S.S n) a (S.nonneg n)))
  exact ⟨hh.1, (hn (w, a)).1, (hn (w, a)).2⟩

end EllipticLaw.Section4
