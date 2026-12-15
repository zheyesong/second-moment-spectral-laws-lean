module

public import EllipticLaw.Section5.PlanarInverseDistanceBounds

/-! # Uniform local L1 removal of symmetric Brown regularization -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem symmetric_regularization_finite_area_error {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun z => |fockRegularizedLogPotential S a η z -
      fockZeroHeightLogPotentialRepresentative S a z|) E ∧
      (∫ z in E, |fockRegularizedLogPotential S a η z -
        fockZeroHeightLogPotentialRepresentative S a z|) ≤
          η * ((volume.real E + planarInverseExcessConstant) / 2) := by
  have hDer := symmetric_height_derivative_finite_area_bound a E
  have hOff : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ≠ a i :=
    ae_all_iff.mpr (fun i => Measure.ae_ne (volume : Measure ℂ) (a i))
  have hErrorBound : ∀ᵐ z ∂(volume.restrict E),
      |fockRegularizedLogPotential S a η z - fockZeroHeightLogPotentialRepresentative S a z| ≤
        η * symmetricHeightDerivativeBound a z := by
    filter_upwards [ae_restrict_of_ae hOff] with z hz
    exact symmetric_regularization_error_bound S hS hSym a z hz hη
  have hMeas : AEStronglyMeasurable (fun z => |fockRegularizedLogPotential S a η z -
      fockZeroHeightLogPotentialRepresentative S a z|) (volume.restrict E) :=
    ((((fockRegularizedLogPotential_continuous S hS a hη).measurable.aemeasurable).sub
      (fockZeroHeightLogPotentialRepresentative_aemeasurable S hS a)).abs.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hDom := hDer.1.const_mul η
  have hError : Integrable (fun z => |fockRegularizedLogPotential S a η z -
      fockZeroHeightLogPotentialRepresentative S a z|) (volume.restrict E) := by
    apply hDom.mono' hMeas
    filter_upwards [hErrorBound] with z hz
    simpa only [Real.norm_eq_abs, abs_abs] using hz
  refine ⟨hError, ?_⟩
  calc
    _ ≤ ∫ z in E, η * symmetricHeightDerivativeBound a z := integral_mono_ae hError hDom hErrorBound
    _ = η * ∫ z in E, symmetricHeightDerivativeBound a z := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hDer.2 hη.le

theorem symmetric_regularization_closedDisk_error {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ z in Metric.closedBall (0 : ℂ) R, |fockRegularizedLogPotential S a η z -
      fockZeroHeightLogPotentialRepresentative S a z|) ≤
        η * ((volume.real (Metric.closedBall (0 : ℂ) R) + planarInverseExcessConstant) / 2) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : ℂ) R).measure_lt_top⟩
  exact (symmetric_regularization_finite_area_error S hS hSym a _ hη).2

theorem symmetric_regularization_sequence_local_error_tendsto
    (S : GeneralProfileSequence) (hSym : ∀ n i j, S.S n i j = S.S n j i)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (R : ℝ) (η : ℕ → ℝ)
    (hη : ∀ n, 0 < η n) (hZero : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |fockRegularizedLogPotential (S.S n) (a n) (η n) z -
        fockZeroHeightLogPotentialRepresentative (S.S n) (a n) z|) atTop (nhds 0) := by
  have hh := hZero.mul_const ((volume.real (Metric.closedBall (0 : ℂ) R) + planarInverseExcessConstant) / 2)
  rw [zero_mul] at hh
  exact squeeze_zero (fun n => integral_nonneg (fun z => abs_nonneg _))
    (fun n => symmetric_regularization_closedDisk_error (S.S n) (S.nonneg n) (hSym n) (a n) R (hη n)) hh

end EllipticLaw.Section5
