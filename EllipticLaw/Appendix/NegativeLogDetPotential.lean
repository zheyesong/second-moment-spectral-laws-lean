module

public import EllipticLaw.Appendix.PlanarNegativePotential
public import EllipticLaw.Appendix.PlanarSpectralPotential
public import EllipticLaw.Appendix.LocalDeterminantConcentration
public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz

/-! # A uniform planar square-integral bound for negative log determinants

The bound is weaker than the sharp constant in (2.16), but independent of the
matrix dimension and entries. Algebraic multiplicities are retained throughout.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem negative_normalizedLogDet_le_averaged_kernel (A : Matrix ι ι ℂ) (z : ℂ)
    (hz : characteristicDeterminant A z ≠ 0) :
    max 0 (-normalizedLogDet A z) ≤
      ∫ w, logCutoffGap 1 (z - w) ∂empiricalEigenvalueMeasure A := by
  rw [normalizedLogDet_eq_empirical_potential A z hz]
  apply max_le
  · exact integral_nonneg (fun w => logCutoffGap_nonneg 1 (z - w))
  · rw [← integral_neg]
    apply integral_mono (empiricalEigenvalueMeasure_integrable A _)
      (empiricalEigenvalueMeasure_integrable A _)
    intro w
    simpa only [logCutoffGap, Real.log_one, zero_sub] using!
      (le_max_right 0 (-Real.log ‖z - w‖))

theorem negative_normalizedLogDet_planar_square_bound (A : Matrix ι ι ℂ) :
    Integrable (fun z : ℂ => max 0 (-normalizedLogDet A z) ^ 2) volume ∧
      (∫ z : ℂ, max 0 (-normalizedLogDet A z) ^ 2) ≤ 2 * Real.pi := by
  have hh := planar_averaged_negative_log_square_bound (empiricalEigenvalueMeasure A)
  have hN : Measurable (fun z : ℂ => normalizedLogDet A z) := by
    have hT : Measurable (fun z : ℂ => (A, z)) := measurable_const.prodMk measurable_id
    have hh := (normalizedLogDet_joint_measurable (ι := ι)).comp hT
    simpa only [Function.comp_def] using! hh
  have hm : Measurable (fun z : ℂ => max 0 (-normalizedLogDet A z) ^ 2) :=
    (measurable_const.max hN.neg).pow_const 2
  have hb : ∀ᵐ z ∂(volume : Measure ℂ), max 0 (-normalizedLogDet A z) ^ 2 ≤
      (∫ w, logCutoffGap 1 (z - w) ∂empiricalEigenvalueMeasure A) ^ 2 := by
    filter_upwards [ae_characteristicDeterminant_ne_zero A] with z hz
    simpa only [pow_two] using! mul_self_le_mul_self (le_max_left _ _)
      (negative_normalizedLogDet_le_averaged_kernel A z hz)
  have hi := hh.1.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ (fun z => sq_nonneg _)) hb
  exact ⟨hi, (integral_mono_ae hi hh.1 hb).trans hh.2⟩

theorem negative_normalizedLogDet_local_integral_bound (A : Matrix ι ι ℂ)
    (s : Set ℂ) (hs : volume s ≠ ∞) :
    IntegrableOn (fun z : ℂ => max 0 (-normalizedLogDet A z)) s ∧
      (∫ z in s, max 0 (-normalizedLogDet A z)) ^ 2 ≤ 2 * Real.pi * volume.real s := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hh := negative_normalizedLogDet_planar_square_bound A
  have h2 : Integrable (fun z : ℂ => max 0 (-normalizedLogDet A z) ^ 2) (volume.restrict s) :=
    hh.1.mono_measure Measure.restrict_le_self
  have hN : Measurable (fun z : ℂ => normalizedLogDet A z) := by
    have hT : Measurable (fun z : ℂ => (A, z)) := measurable_const.prodMk measurable_id
    have ht := (normalizedLogDet_joint_measurable (ι := ι)).comp hT
    simpa only [Function.comp_def] using! ht
  have h1 : Integrable (fun z : ℂ => max 0 (-normalizedLogDet A z)) (volume.restrict s) := by
    apply ((integrable_const (1 : ℝ)).add h2).mono_nonneg
      (measurable_const.max hN.neg).aestronglyMeasurable
      (ae_of_all _ (fun z => le_max_left _ _))
    apply ae_of_all
    intro z
    change max 0 (-normalizedLogDet A z) ≤ 1 + max 0 (-normalizedLogDet A z) ^ 2
    nlinarith [sq_nonneg (max 0 (-normalizedLogDet A z) - 1)]
  have hCS := integral_square_le_mass_mul_square_integral (volume.restrict s) h1 h2
  have h2b : (∫ z in s, max 0 (-normalizedLogDet A z) ^ 2) ≤ 2 * Real.pi := by
    apply le_trans ?_ hh.2
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun z => sq_nonneg _)) hh.1
  refine ⟨h1, ?_⟩
  have hb := mul_le_mul_of_nonneg_left h2b
    (show 0 ≤ (volume.restrict s).real Set.univ from ENNReal.toReal_nonneg)
  have ht := hCS.trans hb
  simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using! ht

theorem negative_normalizedLogDet_tail_integral_bound (A : Matrix ι ι ℂ)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => max 0 (-normalizedLogDet A z))
      {z | R ≤ max 0 (-normalizedLogDet A z)} ∧
      (∫ z in {z | R ≤ max 0 (-normalizedLogDet A z)}, max 0 (-normalizedLogDet A z)) ≤
        2 * Real.pi / R := by
  let f : ℂ → ℝ := fun z => max 0 (-normalizedLogDet A z)
  have hN : Measurable (fun z : ℂ => normalizedLogDet A z) := by
    have hT : Measurable (fun z : ℂ => (A, z)) := measurable_const.prodMk measurable_id
    have ht := (normalizedLogDet_joint_measurable (ι := ι)).comp hT
    simpa only [Function.comp_def] using! ht
  have hf : Measurable f := measurable_const.max hN.neg
  have hs : MeasurableSet {z | R ≤ f z} := measurableSet_le measurable_const hf
  have hh := negative_normalizedLogDet_planar_square_bound A
  have hb (z : ℂ) : {z | R ≤ f z}.indicator f z ≤ R⁻¹ * f z ^ 2 := by
    by_cases hz : R ≤ f z
    · rw [Set.indicator_of_mem (show z ∈ {z | R ≤ f z} from hz)]
      have hf0 : 0 ≤ f z := le_max_left _ _
      have hm := mul_le_mul_of_nonneg_right hz hf0
      rw [mul_comm R⁻¹]
      apply (le_mul_inv_iff₀ hR).mpr
      simpa only [pow_two, mul_comm] using! hm
    · rw [Set.indicator_of_notMem (show z ∉ {z | R ≤ f z} from hz)]
      positivity
  have hi : Integrable ({z | R ≤ f z}.indicator f) (volume : Measure ℂ) := by
    apply (hh.1.const_mul R⁻¹).mono_nonneg (hf.indicator hs).aestronglyMeasurable
      (ae_of_all _ (fun z => Set.indicator_nonneg (fun z hz => le_max_left _ _) z))
    exact ae_of_all _ hb
  have hiOn : IntegrableOn f {z | R ≤ f z} := (integrable_indicator_iff hs).mp hi
  have hInt := integral_mono hi (hh.1.const_mul R⁻¹) hb
  rw [integral_indicator hs, integral_const_mul] at hInt
  refine ⟨hiOn, hInt.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr hR.le)
  simpa only [div_eq_mul_inv, mul_comm] using! ht

end EllipticLaw
