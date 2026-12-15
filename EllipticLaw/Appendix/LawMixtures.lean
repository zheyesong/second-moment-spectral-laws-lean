module

public import EllipticLaw.Appendix.TruncationSupport

/-! # Appendix A.5: probability mixtures and their independent replacement coupling -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

def lawMixture (μ ν : Measure Ω) (p : ℝ≥0) : Measure Ω := (1 - p) • μ + p • ν

theorem lawMixture_probability (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℝ≥0) (hp : p ≤ 1) : IsProbabilityMeasure (lawMixture μ ν p) := by
  constructor
  simp only [lawMixture, Measure.add_apply, Measure.smul_apply, measure_univ]
  rw [← add_smul, tsub_add_cancel_of_le hp, one_smul]

instance lawMixture_finite (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : ℝ≥0) : IsFiniteMeasure (lawMixture μ ν p) := by
  unfold lawMixture
  infer_instance

theorem integral_lawMixture {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ ν : Measure Ω) (p : ℝ≥0) {f : Ω → F} (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    (∫ x, f x ∂lawMixture μ ν p) = (1 - p : ℝ≥0) • (∫ x, f x ∂μ) + p • (∫ x, f x ∂ν) := by
  rw [lawMixture, integral_add_measure hfμ.smul_measure_nnreal hfν.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]

theorem integral_lawMixture_real_coefficients {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ ν : Measure Ω) (p : ℝ≥0) (hp : p ≤ 1) {f : Ω → F}
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    (∫ x, f x ∂lawMixture μ ν p) =
      (1 - (p : ℝ)) • (∫ x, f x ∂μ) + (p : ℝ) • (∫ x, f x ∂ν) := by
  simpa only [NNReal.smul_def, NNReal.coe_sub hp, NNReal.coe_one] using integral_lawMixture μ ν p hfμ hfν

theorem integrable_lawMixture {F : Type*} [NormedAddCommGroup F]
    (μ ν : Measure Ω) (p : ℝ≥0) {f : Ω → F} (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    Integrable f (lawMixture μ ν p) :=
  hfμ.smul_measure_nnreal.add_measure hfν.smul_measure_nnreal

theorem memLp_lawMixture {F : Type*} [NormedAddCommGroup F]
    (μ ν : Measure Ω) (p : ℝ≥0) {f : Ω → F} {q : ℝ≥0∞}
    (hfμ : MemLp f q μ) (hfν : MemLp f q ν) : MemLp f q (lawMixture μ ν p) :=
  hfμ.smul_measure_nnreal.add_measure hfν.smul_measure_nnreal

theorem ae_lawMixture (μ ν : Measure Ω) (p : ℝ≥0) {q : Ω → Prop}
    (hμ : ∀ᵐ x ∂μ, q x) (hν : ∀ᵐ x ∂ν, q x) : ∀ᵐ x ∂lawMixture μ ν p, q x :=
  ae_add_measure_iff.mpr ⟨ae_smul_measure hμ (1 - p), ae_smul_measure hν p⟩

theorem lawMixture_centered {d : ℕ} (μ ν : Measure (Coordinates d)) (p : ℝ≥0)
    (hμ : Integrable (fun x : Coordinates d => x) μ)
    (hν : Integrable (fun x : Coordinates d => x) ν)
    (hmμ : (∫ x : Coordinates d, x ∂μ) = 0) (hmν : (∫ x : Coordinates d, x ∂ν) = 0) :
    (∫ x : Coordinates d, x ∂lawMixture μ ν p) = 0 := by
  rw [integral_lawMixture μ ν p hμ hν, hmμ, hmν, smul_zero, smul_zero, add_zero]

theorem lawMixture_covariance {d : ℕ} (μ ν : Measure (Coordinates d)) (p : ℝ≥0)
    (hμ : ∀ i j, Integrable (fun x : Coordinates d => x i * x j) μ)
    (hν : ∀ i j, Integrable (fun x : Coordinates d => x i * x j) ν) :
    coordinateCovariance (lawMixture μ ν p) =
      (1 - p : ℝ≥0) • coordinateCovariance μ + p • coordinateCovariance ν := by
  ext i j
  exact integral_lawMixture μ ν p (hμ i j) (hν i j)

theorem lawMixture_density_bound {d : ℕ} (μ ν : Measure (Coordinates d)) (p C D : ℝ≥0)
    (hμ : μ ≤ (C : ℝ≥0∞) • volume) (hν : ν ≤ (D : ℝ≥0∞) • volume) :
    lawMixture μ ν p ≤ (((1 - p) * C + p * D : ℝ≥0) : ℝ≥0∞) • volume := by
  calc
    lawMixture μ ν p ≤ (1 - p) • ((C : ℝ≥0∞) • volume) + p • ((D : ℝ≥0∞) • volume) :=
      add_le_add (smul_le_smul_left (1 - p) hμ) (smul_le_smul_left p hν)
    _ = _ := by
      ext T hT
      change ((1 - p : ℝ≥0) : ℝ≥0∞) * ((C : ℝ≥0∞) * volume T) +
        (p : ℝ≥0∞) * ((D : ℝ≥0∞) * volume T) = _
      simp only [Measure.smul_apply, smul_eq_mul, ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]

theorem lawMixture_density_bound_sum {d : ℕ} (μ ν : Measure (Coordinates d)) (p C D : ℝ≥0)
    (hp : p ≤ 1) (hμ : μ ≤ (C : ℝ≥0∞) • volume) (hν : ν ≤ (D : ℝ≥0∞) • volume) :
    lawMixture μ ν p ≤ ((C + D : ℝ≥0) : ℝ≥0∞) • volume := by
  apply (lawMixture_density_bound μ ν p C D hμ hν).trans
  have hcoeff : (1 - p) * C + p * D ≤ C + D := by
    have hC : (1 - p) * C ≤ C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (tsub_le_self : (1 - p : ℝ≥0) ≤ 1) (show 0 ≤ C from zero_le)
    have hD : p * D ≤ D := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (show 0 ≤ D from zero_le)
    exact add_le_add hC hD
  intro T
  exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hcoeff) (show (0 : ℝ≥0∞) ≤ volume T from zero_le)

theorem lawMixture_covariance_real_coefficients {d : ℕ} (μ ν : Measure (Coordinates d)) (p : ℝ≥0)
    (hp : p ≤ 1) (hμ : ∀ i j, Integrable (fun x : Coordinates d => x i * x j) μ)
    (hν : ∀ i j, Integrable (fun x : Coordinates d => x i * x j) ν) :
    coordinateCovariance (lawMixture μ ν p) =
      (1 - (p : ℝ)) • coordinateCovariance μ + (p : ℝ) • coordinateCovariance ν := by
  ext i j
  exact integral_lawMixture_real_coefficients μ ν p hp (hμ i j) (hν i j)

def replacementCoupling (μ ν : Measure Ω) (p : ℝ≥0) : Measure (Ω × Ω) :=
  (1 - p) • Measure.map (fun x => (x, x)) μ + p • μ.prod ν

theorem replacementCoupling_fst (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℝ≥0) (hp : p ≤ 1) : Measure.map Prod.fst (replacementCoupling μ ν p) = μ := by
  rw [replacementCoupling, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst (show Measurable (fun x : Ω => (x, x)) from
      measurable_id.prodMk measurable_id)]
  have he : (Prod.fst ∘ (fun x : Ω => (x, x))) = id := rfl
  rw [he, Measure.map_id, (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    ← add_smul, tsub_add_cancel_of_le hp, one_smul]

theorem replacementCoupling_snd (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℝ≥0) : Measure.map Prod.snd (replacementCoupling μ ν p) = lawMixture μ ν p := by
  rw [replacementCoupling, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd (show Measurable (fun x : Ω => (x, x)) from
      measurable_id.prodMk measurable_id)]
  have he : (Prod.snd ∘ (fun x : Ω => (x, x))) = id := rfl
  rw [he, Measure.map_id, (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  rfl

end EllipticLaw
