module

public import EllipticLaw.Section4.RowLogMomentComparison
public import EllipticLaw.Section4.PhaseAlmostEverywhereNonzero
public import EllipticLaw.Section4.BoundedPhaseMoments

/-! # The actual polynomial logarithm compared to its permanent pressure

The relative fourth moment remains explicit. No asymptotic fourth-moment
estimate is assumed implicitly by this finite comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem phase_log_pressure_comparison (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {R : ℝ} (hR : ∀ᵐ z ∂L.law, ‖z‖ ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (w : PermutationPhases (Fin n)) (S : Profile (Fin n)), (∀ i j, 0 ≤ S i j) →
      ∀ a : Fin n → ℂ, ∀ᵐ z ∂(volume : Measure ℂ),
      let M := Matrix.permanent (activityMatrix S (diagonalActivity a z))
      let V := ∫ x, ‖randomPolynomialValue w S a z x‖ ^ 4 ∂sampleMeasure L (Fin n)
      let r := momentRatio n M V
      (∫ x, |Real.log ‖randomPolynomialValue w S a z x‖ / n - permanentPressure S a z|
        ∂sampleMeasure L (Fin n)) ≤
      K * (Real.sqrt r + r + Real.sqrt (1 / (n : ℝ))) := by
  obtain ⟨K, hK, hb⟩ := row_affine_log_moment_comparison L hB hβ hEntry
  refine ⟨K, hK, ?_⟩
  intro n hn w S hS a
  filter_upwards [ae_randomPolynomialValue_ne_zero L w S a] with z hz
  have hh := hb hn (randomPolynomialValue w S a z)
    (randomPolynomialValue_continuous w S a z).measurable
    (randomPolynomialValue_isAffineInRows w S a z) hz
    (randomPolynomialValue_square_integrable L w S a z)
    (randomPolynomialValue_norm_power_integrable L hR w S a z 4)
  dsimp only at hh
  have hm : (∫ x, ‖randomPolynomialValue w S a z x‖ ^ 2
      ∂Measure.pi (fun _ : Fin n => rowMeasure L (Fin n))) =
      Matrix.permanent (activityMatrix S (diagonalActivity a z)) :=
    secondMoment_eq_permanent L w S hS a z
  rw [hm] at hh
  simpa only [pressure, permanentPressure, Fintype.card_fin] using! hh

end EllipticLaw.Section4
