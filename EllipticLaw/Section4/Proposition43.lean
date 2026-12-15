module

public import EllipticLaw.Section4.PressureRescaling

/-! # Proposition 4.3: expected and almost-sure local comparison with permanent pressure

The expected conclusion is uniform over all diagonal centers and unit permutation
phases. The almost-sure conclusion permits every coupling across dimensions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem proposition43_expected (L : EntryLaw) (S : GeneralProfileSequence)
    (D : PressureRescaling S) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    Tendsto (uniformLocalLogPressureError L.toCenteredUnitLaw S E) atTop (nhds 0) :=
  uniformLocalLogPressureError_tendsto L S D.row D.col D.row_nonneg D.col_nonneg
    D.bound_pos D.row_bound D.col_bound D.diffuse D.cost_bounded E

theorem proposition43_almostSure (L : EntryLaw) (S : GeneralProfileSequence)
    (D : PressureRescaling S) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∫ z in E,
      matrixPhasePressureError (w n) (S.S n) (a n) (X n) (x, z)) atTop (nhds 0) := by
  apply ae_local_pressure_of_expected_and_concentration L w S.S a μ X hX hlaw E
  · intro η hη
    filter_upwards [dini_uniform_local_pressure_small L S D.row D.col D.row_nonneg D.col_nonneg
      D.bound_pos D.row_bound D.col_bound D.diffuse D.cost_bounded E η hη] with n hn
    exact ⟨(hn (w n) (a n)).1, (hn (w n) (a n)).2.2⟩
  · simpa only [canonicalPhaseMean] using!
      ae_local_normalizedPhaseLog_concentration L.toCenteredUnitLaw hB hβ hEntry w S.S a μ X hX hlaw
        ((volume : Measure ℂ).restrict E)

theorem proposition43_almostSure_integer_disks (L : EntryLaw) (S : GeneralProfileSequence)
    (D : PressureRescaling S) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    ∀ᵐ x ∂μ, ∀ k : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (k : ℝ),
      matrixPhasePressureError (w n) (S.S n) (a n) (X n) (x, z)) atTop (nhds 0) := by
  apply ae_all_iff.mpr
  intro k
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) (k : ℝ))) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) (k : ℝ)).measure_lt_top.ne
  exact proposition43_almostSure L S D hB hβ hEntry w a μ X hX hlaw _

end EllipticLaw.Section4
