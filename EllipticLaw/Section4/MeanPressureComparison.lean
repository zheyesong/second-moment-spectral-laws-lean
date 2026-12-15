module

public import EllipticLaw.Section4.DiniLocalPressureLimit

/-! # The deterministic mean potential compared with the permanent pressure -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def canonicalPhaseMean (L : CenteredUnitLaw) (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) : ℝ := ∫ x, normalizedPhaseLog w a (randomMatrix S x) z ∂sampleMeasure L ι

def meanPhasePressureError (L : CenteredUnitLaw) (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) : ℝ := |canonicalPhaseMean L w S a z - permanentPressure S a z|

theorem meanPhasePressureError_measurable (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) : Measurable (meanPhasePressureError L w S a) :=
  ((normalizedPhaseLog_canonical_mean_measurable L w S a).sub (permanentPressure_measurable S a)).abs

theorem meanPhasePressureError_pointwise (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ) :
    meanPhasePressureError L.toCenteredUnitLaw w S a z ≤
      ∫ x, phaseLogPressureError w S a (x, z) ∂sampleMeasure L.toCenteredUnitLaw (Fin n) := by
  have hi : Integrable (fun x => normalizedPhaseLog w a (randomMatrix S x) z)
      (sampleMeasure L.toCenteredUnitLaw (Fin n)) := by
    simpa only [normalizedPhaseLog, randomPolynomialValue, Fintype.card_fin] using!
      (randomPolynomialValue_log_integrable L w S a z).div_const n
  have hh := norm_integral_le_integral_norm (μ := sampleMeasure L.toCenteredUnitLaw (Fin n))
    (fun x => normalizedPhaseLog w a (randomMatrix S x) z - permanentPressure S a z)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at hh
  simpa only [Real.norm_eq_abs, canonicalPhaseMean, meanPhasePressureError, phaseLogPressureError] using! hh

theorem meanPhasePressureError_integrable_bound (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ)
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    (hJoint : Integrable (phaseLogPressureError w S a)
      ((sampleMeasure L.toCenteredUnitLaw (Fin n)).prod ((volume : Measure ℂ).restrict E))) :
    IntegrableOn (meanPhasePressureError L.toCenteredUnitLaw w S a) E ∧
      (∫ z in E, meanPhasePressureError L.toCenteredUnitLaw w S a z) ≤
        localLogPressureError L.toCenteredUnitLaw w S a E := by
  let μ := sampleMeasure L.toCenteredUnitLaw (Fin n)
  let ν := (volume : Measure ℂ).restrict E
  have hi : Integrable (meanPhasePressureError L.toCenteredUnitLaw w S a) ν :=
    hJoint.integral_prod_right.mono_nonneg
      (meanPhasePressureError_measurable L.toCenteredUnitLaw w S a).aestronglyMeasurable
      (ae_of_all ν (fun z => abs_nonneg _)) (ae_of_all ν (meanPhasePressureError_pointwise L w S a))
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi hJoint.integral_prod_right (meanPhasePressureError_pointwise L w S a)
  have hSwap := integral_integral_swap (f := fun x z => phaseLogPressureError w S a (x, z)) hJoint
  exact hh.trans_eq hSwap.symm

end EllipticLaw.Section4
