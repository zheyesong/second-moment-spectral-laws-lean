module

public import EllipticLaw.Section5.BoundedRadialProfileSequence

/-! # Theorem 5.3: constructive sufficiency for every positive bound M -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem theorem53_profile_realization (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    ∃ S : GeneralProfileSequence, VanishingMaxEntry S ∧ HasLogarithmicRowTails S ∧
      (∀ n i, (∑ j, S.S n i j) ≤ M) ∧ (∀ n j, (∑ i, S.S n i j) ≤ M) ∧
      ∀ t, Tendsto (fun n => scalarPermanentPressure (S.S n) t) atTop (nhds (radialLogPressure ν t)) := by
  exact ⟨boundedRealizingProfileSequence ν hM hBound hRatio,
    boundedRealizingProfileSequence_vanishing ν hM hBound hRatio,
    boundedRealizingProfileSequence_row_tails ν hM hBound hRatio,
    fun n => (boundedRealizingProfile_bounds ν hM hBound hRatio n).2.2.1,
    fun n => (boundedRealizingProfile_bounds ν hM hBound hRatio n).2.2.2,
    boundedRealizingProfile_pressure_tendsto ν hM hBound hRatio⟩

theorem theorem53_brown_realization (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hRot : RotationInvariant (ν : Measure ℂ))
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    let S := boundedRealizingProfileSequence ν hM hBound hRatio
    Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (fun _ => 0)) atTop (nhds ν) := by
  exact (fockBrown_weak_target_iff_scalar_pressure _
    (boundedRealizingProfileSequence_vanishing ν hM hBound hRatio)
    (boundedRealizingProfileSequence_row_tails ν hM hBound hRatio) ν hRot
    (compact_log_norm_square_integrable _ hBound)).mpr
      (boundedRealizingProfile_pressure_tendsto ν hM hBound hRatio)

theorem theorem53_ESD_realization (L : EntryLaw) (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hRot : RotationInvariant (ν : Measure ℂ))
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ = Measure.map (randomMatrix (boundedRealizingProfile ν M n))
      (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    TendstoInMeasure μ (fun n ω => boundedLipschitzDist
      (empiricalEigenvalueMeasure (X n ω)) (ν : Measure ℂ)) atTop (fun _ => 0) := by
  exact (fockBrown_empirical_radial_target_inProbability_criterion L
    (boundedRealizingProfileSequence ν hM hBound hRatio)
    (boundedRealizingProfileSequence_vanishing ν hM hBound hRatio)
    (boundedRealizingProfileSequence_row_tails ν hM hBound hRatio) μ X hX hLaw ν hRot
    (compact_log_norm_square_integrable _ hBound)).mpr
      (boundedRealizingProfile_pressure_tendsto ν hM hBound hRatio)

theorem theorem53_ESD_realization_almostSure (L : EntryLaw) (ν : ProbabilityMeasure ℂ)
    {M : ℝ} (hM : 0 < M) (hRot : RotationInvariant (ν : Measure ℂ))
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, Measure.map (X n) μ = Measure.map (randomMatrix (boundedRealizingProfile ν M n))
      (Section4.sampleMeasure L.toCenteredUnitLaw (Fin (n + 1)))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbabilityMeasure (X n ω)) atTop (nhds ν) := by
  exact (fockBrown_empirical_radial_target_almostSure_criterion L
    (boundedRealizingProfileSequence ν hM hBound hRatio)
    (boundedRealizingProfileSequence_vanishing ν hM hBound hRatio)
    (boundedRealizingProfileSequence_row_tails ν hM hBound hRatio) hB hβ hEntry μ X hX hLaw ν hRot
    (compact_log_norm_square_integrable _ hBound)).mpr
      (boundedRealizingProfile_pressure_tendsto ν hM hBound hRatio)

end EllipticLaw.Section5
