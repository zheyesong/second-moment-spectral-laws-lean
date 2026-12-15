module

public import EllipticLaw.Section4.ZeroPressurePotentialTriangle

/-! # The expected zero-potential error under the prescribed matrix marginal law -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem mean_localPotentialDistance_zeroMeasure_bound (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin (n + 1))) (S : Profile (Fin (n + 1))) (a : Fin (n + 1) → ℂ)
    (hS : ∀ i j, 0 ≤ S i j)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : Measurable X)
    (hlaw : Measure.map X m = Measure.map (randomMatrix S) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {C : ℝ} (hC : ∀ᵐ v ∂ν, ‖v‖ ≤ C) (T : ℝ)
    (hCanon : Integrable (phaseLogPressureError w S a)
      ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod
        ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)))) :
    Integrable (fun ω => localPotentialDistance (zeroMeasure w a (X ω)) ν T) m ∧
    (∫ ω, localPotentialDistance (zeroMeasure w a (X ω)) ν T ∂m) ≤
      localLogPressureError L.toCenteredUnitLaw w S a (Metric.closedBall (0 : ℂ) T) +
        ∫ z in Metric.closedBall (0 : ℂ) T, |permanentPressure S a z - measureLogPotential ν z| := by
  let E := Metric.closedBall (0 : ℂ) T
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) T).measure_lt_top.ne
  let D := ∫ z in E, |permanentPressure S a z - measureLogPotential ν z|
  have hMarg := matrix_pressure_error_marginal L w S a m X hX hlaw E hCanon
  have hMajor : Integrable (fun ω => (∫ z in E, matrixPhasePressureError w S a X (ω, z)) + D) m :=
    hMarg.1.integral_prod_left.add (integrable_const _)
  have hBound (ω : Ω) : localPotentialDistance (zeroMeasure w a (X ω)) ν T ≤
      (∫ z in E, matrixPhasePressureError w S a X (ω, z)) + D :=
    (zero_pressure_potential_triangle w S a (X ω) hS ν hC T).2.2
  have hi : Integrable (fun ω => localPotentialDistance (zeroMeasure w a (X ω)) ν T) m :=
    hMajor.mono_nonneg
      (localPotentialDistance_random_zeroMeasure_measurable w a hX ν T).aestronglyMeasurable
      (ae_of_all _ (fun ω => localPotentialDistance_nonneg _ _ _)) (ae_of_all _ hBound)
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi hMajor hBound
  rw [integral_add hMarg.1.integral_prod_left (integrable_const _), integral_const,
    probReal_univ, one_smul, hMarg.2] at hh
  exact hh

end EllipticLaw.Section4
