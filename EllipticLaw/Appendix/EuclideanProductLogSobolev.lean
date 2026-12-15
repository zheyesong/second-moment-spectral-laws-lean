module

public import EllipticLaw.Appendix.ProductLogSobolev
public import EllipticLaw.Appendix.EuclideanAppendGeometry

/-! # The product LSI constant is the maximum of the block constants -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

def euclideanProductLaw {n m : ℕ} (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m)) :
    Measure (Coordinates (n + m)) := Measure.map (euclideanAppend n m) (μ.prod ν)

theorem euclideanAppend_measurePreserving {n m : ℕ}
    (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m)) :
    MeasurePreserving (euclideanAppend n m) (μ.prod ν) (euclideanProductLaw μ ν) :=
  ⟨(euclideanAppend n m).continuous.measurable, rfl⟩

instance euclideanProductLaw_probability {n m : ℕ}
    (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (euclideanProductLaw μ ν) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (euclideanAppend n m).continuous.measurable.aemeasurable).mpr inferInstance

theorem euclideanProductLaw_ae_norm_bounded {n m : ℕ}
    (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B : ℝ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ A) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ B) :
    ∃ R : ℝ, ∀ᵐ z ∂euclideanProductLaw μ ν, ‖z‖ ≤ R := by
  let T := (euclideanAppend n m).toContinuousLinearMap
  refine ⟨‖T‖ * max A B, ?_⟩
  change ∀ᵐ z ∂Measure.map (euclideanAppend n m) (μ.prod ν), ‖z‖ ≤ ‖T‖ * max A B
  rw [ae_map_iff (euclideanAppend n m).continuous.measurable.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards [product_ae_norm_bounded hμ hν] with p hp
  exact (T.le_opNorm p).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg T))

theorem HasLogSobolev.euclidean_product {n m : ℕ}
    (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B C D : ℝ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ A) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ B)
    (hLSμ : HasLogSobolev μ C) (hLSν : HasLogSobolev ν D) :
    HasLogSobolev (euclideanProductLaw μ ν) (max C D) := by
  refine ⟨hLSμ.1.trans (le_max_left _ _), ?_⟩
  intro F hF
  let e := euclideanAppend n m
  let G : Coordinates n × Coordinates m → ℝ := fun p => F (e p)
  have hG : ContDiff ℝ 1 G := hF.comp e.contDiff
  have hDG (p : Coordinates n × Coordinates m) :
      fderiv ℝ G p = (fderiv ℝ F (e p)).comp e.toContinuousLinearMap :=
    ((hF.differentiable (by norm_num) (e p)).hasFDerivAt.comp p e.hasFDerivAt).fderiv
  have henergy (p : Coordinates n × Coordinates m) :
      ‖productGradientLeft G p‖ ^ 2 + ‖productGradientRight G p‖ ^ 2 =
        ‖fderiv ℝ F (e p)‖ ^ 2 := by
    simp only [productGradientLeft, productGradientRight, hDG, ContinuousLinearMap.comp_assoc]
    exact euclideanAppend_dual_norm_square (fderiv ℝ F (e p))
  have hs := product_ae_norm_bounded hμ hν
  have hEL : Continuous (fun p => ‖productGradientLeft G p‖ ^ 2) :=
    ((hG.continuous_fderiv (by norm_num)).clm_comp continuous_const).norm.pow 2
  have hER : Continuous (fun p => ‖productGradientRight G p‖ ^ 2) :=
    ((hG.continuous_fderiv (by norm_num)).clm_comp continuous_const).norm.pow 2
  have hiL := continuous_integrable_of_ae_norm_le (μ.prod ν) hs hEL
  have hiR := continuous_integrable_of_ae_norm_le (μ.prod ν) hs hER
  have hEnt : functionalEntropy (euclideanProductLaw μ ν) (fun x => F x ^ 2) =
      functionalEntropy (μ.prod ν) (fun p => G p ^ 2) := by
    exact (functionalEntropy_comp_measurePreserving (euclideanAppend_measurePreserving μ ν)
      (hF.continuous.pow 2).measurable).symm
  rw [hEnt]
  have hb := product_logSobolev μ ν hμ hν hLSμ hLSν hG
  have hmax : C * (∫ p, ‖productGradientLeft G p‖ ^ 2 ∂μ.prod ν) +
      D * (∫ p, ‖productGradientRight G p‖ ^ 2 ∂μ.prod ν) ≤
      max C D * ((∫ p, ‖productGradientLeft G p‖ ^ 2 ∂μ.prod ν) +
        ∫ p, ‖productGradientRight G p‖ ^ 2 ∂μ.prod ν) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C D)
      (integral_nonneg (μ := μ.prod ν) (fun p => sq_nonneg ‖productGradientLeft G p‖))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C D)
      (integral_nonneg (μ := μ.prod ν) (fun p => sq_nonneg ‖productGradientRight G p‖))
    nlinarith
  apply (hb.trans hmax).trans_eq
  rw [← integral_add hiL hiR]
  simp_rw [henergy]
  congr 1
  exact integral_comp_measurePreserving (euclideanAppend_measurePreserving μ ν)
    (((hF.continuous_fderiv (by norm_num)).norm.pow 2).measurable.aestronglyMeasurable)

end EllipticLaw
