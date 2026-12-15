module

public import EllipticLaw.Section4.AuxiliaryLocalPressureLimit
public import EllipticLaw.Section4.LocalPressureTransport

/-! # Proposition 4.3: the expected local pressure comparison for Dini laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem dini_uniform_local_pressure_small (L : EntryLaw)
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
        ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod ((volume : Measure ℂ).restrict E)) ∧
      0 ≤ localLogPressureError L.toCenteredUnitLaw w (S.S n) a E ∧
      localLogPressureError L.toCenteredUnitLaw w (S.S n) a E < η := by
  intro η hη
  let A := ((volume : Measure ℂ).restrict E).real Set.univ
  have hA : 0 ≤ A := measureReal_nonneg
  let δ := η / (4 * (A + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (4 * (A + 1)) = η := div_mul_cancel₀ _ (by positivity)
  have hError : A * δ < η / 2 := by nlinarith
  obtain ⟨m, hm⟩ := (L.uniform_randomPolynomial_log_approximation δ hδ).exists
  have hAux := approximation_uniform_local_pressure_small L.toCenteredUnitLaw m S r c hr hc
    hM hrow hcol hDiff hCost E (η / 2) (by linarith)
  filter_upwards [hAux] with n hn
  intro w a
  let Mlaw := boundedEntryApproximationInput L.toCenteredUnitLaw m
  let C := boundedEntryApproximationCoupling L.toCenteredUnitLaw m
  have hDiffRows (z : ℂ) := hm (n := n + 1) (by omega) w (S.S n) a z
  have hh := local_log_pressure_error_transport (L := L) (M := Mlaw) C (n := n + 1) (by omega)
    w (S.S n) a E hDiffRows (hn w a).1
  refine ⟨hh.1, localLogPressureError_nonneg L.toCenteredUnitLaw w (S.S n) a E, hh.2.trans_lt ?_⟩
  have hb := (hn w a).2.2
  change A * δ + localLogPressureError (boundedEntryApproximation L.toCenteredUnitLaw m) w (S.S n) a E < η
  linarith

def uniformLocalLogPressureError (L : CenteredUnitLaw) (S : GeneralProfileSequence) (E : Set ℂ) (n : ℕ) : ℝ :=
  sSup (Set.range (fun θ : PermutationPhases (Fin (n + 1)) × (Fin (n + 1) → ℂ) =>
    localLogPressureError L θ.1 (S.S n) θ.2 E))

theorem uniformLocalLogPressureError_tendsto (L : EntryLaw)
    (S : GeneralProfileSequence) (r c : (n : ℕ) → Fin (n + 1) → ℝ)
    (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    {M : ℝ} (hM : 0 < M)
    (hrow : ∀ n i, ∑ j, rescaleProfile (S.S n) (r n) (c n) i j ≤ M)
    (hcol : ∀ n j, ∑ i, rescaleProfile (S.S n) (r n) (c n) i j ≤ M)
    (hDiff : VanishingMaxEntry (S.rescale r c))
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n))))
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    Tendsto (uniformLocalLogPressureError L.toCenteredUnitLaw S E) atTop (nhds 0) := by
  letI : ∀ n, Nonempty (PermutationPhases (Fin (n + 1)) × (Fin (n + 1) → ℂ)) :=
    fun n => ⟨(permanentPhases (Fin (n + 1)), fun _ => 0)⟩
  apply uniform_sSup_tendsto_zero
  intro η hη
  filter_upwards [dini_uniform_local_pressure_small L S r c hr hc hM hrow hcol hDiff hCost E η hη] with n hn
  intro θ
  exact (hn θ.1 θ.2).2

end EllipticLaw.Section4
