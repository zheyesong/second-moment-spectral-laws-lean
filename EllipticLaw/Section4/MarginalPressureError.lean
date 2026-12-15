module

public import EllipticLaw.Section4.MeanPressureComparison

/-! # Expected pressure error under arbitrary matrix marginal couplings -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

def matrixPhasePressureError (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    (X : Ω → Matrix ι ι ℂ) (p : Ω × ℂ) : ℝ :=
  |normalizedPhaseLog w a (X p.1) p.2 - permanentPressure S a p.2|

theorem matrixPhasePressureError_measurable (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    {X : Ω → Matrix ι ι ℂ} (hX : Measurable X) : Measurable (matrixPhasePressureError w S a X) :=
  ((normalizedPhaseLog_random_joint_measurable w a hX).sub
    ((permanentPressure_measurable S a).comp measurable_snd)).abs

theorem matrix_pressure_error_marginal (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin n) (Fin n) ℂ)
    (hX : Measurable X) (hlaw : Measure.map X μ = Measure.map (randomMatrix S) (sampleMeasure L.toCenteredUnitLaw (Fin n)))
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    (hCanon : Integrable (phaseLogPressureError w S a)
      ((sampleMeasure L.toCenteredUnitLaw (Fin n)).prod ((volume : Measure ℂ).restrict E))) :
    Integrable (matrixPhasePressureError w S a X) (μ.prod ((volume : Measure ℂ).restrict E)) ∧
      (∫ x, (∫ z in E, matrixPhasePressureError w S a X (x, z)) ∂μ) =
        localLogPressureError L.toCenteredUnitLaw w S a E := by
  let ν := (volume : Measure ℂ).restrict E
  let μ₀ := sampleMeasure L.toCenteredUnitLaw (Fin n)
  have hDist : IdentDistrib X (randomMatrix S) μ μ₀ :=
    ⟨hX.aemeasurable, (randomMatrix_continuous S).measurable.aemeasurable, hlaw⟩
  have hFib (z : ℂ) : Integrable (fun x => matrixPhasePressureError w S a X (x, z)) μ ∧
      (∫ x, matrixPhasePressureError w S a X (x, z) ∂μ) =
        ∫ y, phaseLogPressureError w S a (y, z) ∂μ₀ := by
    let H := fun Y : Matrix (Fin n) (Fin n) ℂ => |normalizedPhaseLog w a Y z - permanentPressure S a z|
    have hH : Measurable H := (((normalizedPhaseLog_joint_measurable w a).comp
      (measurable_id.prodMk measurable_const)).sub_const _).abs
    have hd := hDist.comp hH
    exact ⟨hd.integrable_iff.mpr (phaseLogPressureError_fiber_integrable L w S a z), hd.integral_eq⟩
  let B := fun z => ∫ y, phaseLogPressureError w S a (y, z) ∂μ₀
  have hiB : Integrable B ν := hCanon.integral_prod_right
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound ν μ
    ((matrixPhasePressureError_measurable w S a hX).comp measurable_swap) (fun p => abs_nonneg _)
    B hiB (ae_of_all ν (fun z => ⟨(hFib z).1, (hFib z).2.le⟩))
  have hJoint : Integrable (matrixPhasePressureError w S a X) (μ.prod ν) := by
    simpa only [Function.comp_def] using! hh.1.swap
  refine ⟨hJoint, ?_⟩
  calc
    _ = ∫ z, (∫ x, matrixPhasePressureError w S a X (x, z) ∂μ) ∂ν :=
      integral_integral_swap (f := fun x z => matrixPhasePressureError w S a X (x, z)) hJoint
    _ = ∫ z, (∫ y, phaseLogPressureError w S a (y, z) ∂μ₀) ∂ν :=
      integral_congr_ae (ae_of_all ν (fun z => (hFib z).2))
    _ = _ := (integral_integral_swap (f := fun y z => phaseLogPressureError w S a (y, z)) hCanon).symm

end EllipticLaw.Section4
