module

public import EllipticLaw.Section4.PhaseLogConcentration
public import EllipticLaw.Section4.PhaseLogMeasurability

/-! # Normalized fourth moments under arbitrary matrix marginal couplings -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem normalizedPhaseLog_fourth_moment (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Matrix (Fin n) (Fin n) ℂ), Measurable X →
      Measure.map X μ = Measure.map (randomMatrix S) (sampleMeasure L (Fin n)) → ∀ z : ℂ,
      let m := ∫ x, normalizedPhaseLog w a (randomMatrix S x) z ∂sampleMeasure L (Fin n)
      Integrable (fun x => (normalizedPhaseLog w a (X x) z - m) ^ 4) μ ∧
      (∫ x, (normalizedPhaseLog w a (X x) z - m) ^ 4 ∂μ) ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, C, _, hC, hb⟩ := randomPolynomialValue_log_concentration L hB hβ hEntry
  refine ⟨C, hC, ?_⟩
  intro n hn w S a Ω _ μ _ X hX hlaw z m
  have hh := hb hn w S a z
  have hi : Integrable (fun x => (normalizedPhaseLog w a (randomMatrix S x) z - m) ^ 4)
      (sampleMeasure L (Fin n)) := by
    simpa only [normalizedPhaseLog, randomPolynomialValue, Fintype.card_fin, m] using! hh.2.1
  have hbd : (∫ x, (normalizedPhaseLog w a (randomMatrix S x) z - m) ^ 4
      ∂sampleMeasure L (Fin n)) ≤ C / (n : ℝ) ^ 2 := by
    simpa only [normalizedPhaseLog, randomPolynomialValue, Fintype.card_fin, m] using! hh.2.2
  have hdist : IdentDistrib X (randomMatrix S) μ (sampleMeasure L (Fin n)) :=
    ⟨hX.aemeasurable, (randomMatrix_continuous S).measurable.aemeasurable, hlaw⟩
  have ht : Measurable (fun Y : Matrix (Fin n) (Fin n) ℂ => (normalizedPhaseLog w a Y z - m) ^ 4) :=
    (((normalizedPhaseLog_joint_measurable w a).comp
      (measurable_id.prodMk measurable_const)).sub_const m).pow_const 4
  have hd := hdist.comp ht
  exact ⟨hd.integrable_iff.mpr hi, hd.integral_eq.trans_le hbd⟩

end EllipticLaw.Section4
