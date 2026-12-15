module

public import EllipticLaw.Section4.LocalPressureTriangle
public import EllipticLaw.Section4.PhaseLocalConcentration

/-! # From expected pressure comparison and concentration to almost-sure comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem ae_local_pressure_of_expected_and_concentration (L : EntryLaw)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1)))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (randomMatrix (S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    (hExpected : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      Integrable (phaseLogPressureError (w n) (S n) (a n))
        ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod ((volume : Measure ℂ).restrict E)) ∧
      localLogPressureError L.toCenteredUnitLaw (w n) (S n) (a n) E < η)
    (hConcentration : ∀ᵐ x ∂μ, Tendsto (fun n => ∫ z in E,
      |normalizedPhaseLog (w n) (a n) (X n x) z -
        canonicalPhaseMean L.toCenteredUnitLaw (w n) (S n) (a n) z|) atTop (nhds 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∫ z in E,
      matrixPhasePressureError (w n) (S n) (a n) (X n) (x, z)) atTop (nhds 0) := by
  let ν := (volume : Measure ℂ).restrict E
  have hMean : Tendsto (fun n => ∫ z in E,
      meanPhasePressureError L.toCenteredUnitLaw (w n) (S n) (a n) z) atTop (nhds 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      exact Eventually.of_forall (fun n => hb.trans_le (integral_nonneg (fun z => abs_nonneg _)))
    · intro b hb
      filter_upwards [hExpected b hb] with n hn
      exact (meanPhasePressureError_integrable_bound L (w n) (S n) (a n) E hn.1).2.trans_lt hn.2
  have hFib : ∀ᵐ x ∂μ, ∀ n,
      Integrable (phaseLogPressureError (w n) (S n) (a n))
        ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod ν) →
      Integrable (fun z => matrixPhasePressureError (w n) (S n) (a n) (X n) (x, z)) ν := by
    apply ae_all_iff.mpr
    intro n
    by_cases hCanon : Integrable (phaseLogPressureError (w n) (S n) (a n))
      ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod ν)
    · filter_upwards [(matrix_pressure_error_marginal L (w n) (S n) (a n) μ (X n)
        (hX n) (hlaw n) E hCanon).1.prod_right_ae] with x hx
      exact fun _ => hx
    · exact ae_of_all μ (fun _ hh => False.elim (hCanon hh))
  filter_upwards [hFib, hConcentration] with x hx hConc
  have hSum : Tendsto (fun n => (∫ z in E,
      |normalizedPhaseLog (w n) (a n) (X n x) z -
        canonicalPhaseMean L.toCenteredUnitLaw (w n) (S n) (a n) z|) +
      ∫ z in E, meanPhasePressureError L.toCenteredUnitLaw (w n) (S n) (a n) z)
      atTop (nhds 0) := by
    simpa only [add_zero] using! hConc.add hMean
  apply squeeze_zero' (Eventually.of_forall (fun n => integral_nonneg (fun z => abs_nonneg _)))
    ?_ hSum
  filter_upwards [hExpected 1 zero_lt_one] with n hn
  have hiMean := (meanPhasePressureError_integrable_bound L (w n) (S n) (a n) E hn.1).1
  have hm : Measurable (fun z => normalizedPhaseLog (w n) (a n) (X n x) z -
      canonicalPhaseMean L.toCenteredUnitLaw (w n) (S n) (a n) z) :=
    (((normalizedPhaseLog_joint_measurable (w n) (a n)).comp
      (measurable_const.prodMk measurable_id)).sub
      (normalizedPhaseLog_canonical_mean_measurable L.toCenteredUnitLaw (w n) (S n) (a n)))
  exact (local_pressure_triangle ν
    (fun z => normalizedPhaseLog (w n) (a n) (X n x) z)
    (canonicalPhaseMean L.toCenteredUnitLaw (w n) (S n) (a n))
    (permanentPressure (S n) (a n)) (hx n hn.1) hiMean hm).2

end EllipticLaw.Section4
