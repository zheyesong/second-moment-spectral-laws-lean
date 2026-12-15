module

public import EllipticLaw.Appendix.PositiveLogDetPotential
public import EllipticLaw.Appendix.NegativeLogDetPotential
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # Uniform local square-integrability of random logarithmic potentials -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]

theorem random_negative_normalizedLogDet_square_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X) (s : Set ℂ) :
    Integrable (fun p : Ω × ℂ => max 0 (-normalizedLogDet (X p.1) p.2) ^ 2)
      (μ.prod (volume.restrict s)) ∧
      (∫ p : Ω × ℂ, max 0 (-normalizedLogDet (X p.1) p.2) ^ 2 ∂μ.prod (volume.restrict s)) ≤
        2 * Real.pi := by
  have hm : Measurable (fun p : Ω × ℂ => max 0 (-normalizedLogDet (X p.1) p.2) ^ 2) :=
    (measurable_const.max (normalizedLogDet_random_joint_measurable hX).neg).pow_const 2
  have hfib (ω : Ω) :
      Integrable (fun z => max 0 (-normalizedLogDet (X ω) z) ^ 2) (volume.restrict s) ∧
      (∫ z in s, max 0 (-normalizedLogDet (X ω) z) ^ 2) ≤ 2 * Real.pi := by
    have hh := negative_normalizedLogDet_planar_square_bound (X ω)
    exact ⟨hh.1.mono_measure Measure.restrict_le_self,
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _)) hh.1).trans hh.2⟩
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound μ (volume.restrict s)
    hm (fun _ => sq_nonneg _) (fun _ => 2 * Real.pi) (integrable_const _)
    (ae_of_all _ hfib)
  exact ⟨hh.1, by simpa only [integral_const, probReal_univ, one_smul] using! hh.2⟩

theorem random_positive_normalizedLogDet_square_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hF : Integrable (fun ω => matrixFrobeniusSq (X ω)) μ)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hz2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) ν) :
    Integrable (fun p : Ω × ℂ => max 0 (normalizedLogDet (X p.1) p.2) ^ 2) (μ.prod ν) ∧
      (∫ p : Ω × ℂ, max 0 (normalizedLogDet (X p.1) p.2) ^ 2 ∂μ.prod ν) ≤
        2 * (∫ z : ℂ, ‖z‖ ^ 2 ∂ν) +
          ν.real Set.univ * (2 * (∫ ω, matrixFrobeniusSq (X ω) ∂μ) / Fintype.card ι) := by
  have hm : Measurable (fun p : Ω × ℂ => max 0 (normalizedLogDet (X p.1) p.2) ^ 2) :=
    (measurable_const.max (normalizedLogDet_random_joint_measurable hX)).pow_const 2
  have hfib (ω : Ω) :
      Integrable (fun z => max 0 (normalizedLogDet (X ω) z) ^ 2) ν ∧
      (∫ z, max 0 (normalizedLogDet (X ω) z) ^ 2 ∂ν) ≤
        2 * (∫ z : ℂ, ‖z‖ ^ 2 ∂ν) + ν.real Set.univ * (2 * matrixFrobeniusSq (X ω) / Fintype.card ι) := by
    have hmajor : Integrable (fun z : ℂ => 2 * ‖z‖ ^ 2 + 2 * matrixFrobeniusSq (X ω) / Fintype.card ι) ν :=
      (hz2.const_mul 2).add (integrable_const _)
    have hT : Measurable (fun z : ℂ => (ω, z)) := measurable_const.prodMk measurable_id
    have hmeas : Measurable (fun z : ℂ => max 0 (normalizedLogDet (X ω) z) ^ 2) := by
      simpa only [Function.comp_def] using! hm.comp hT
    have hi := hmajor.mono_nonneg hmeas.aestronglyMeasurable
      (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (fun z => positive_normalizedLogDet_square_le (X ω) z))
    refine ⟨hi, ?_⟩
    have hh := integral_mono hi hmajor (fun z => positive_normalizedLogDet_square_le (X ω) z)
    rw [integral_add (hz2.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul] at hh
    exact hh
  have hB : Integrable (fun ω => 2 * (∫ z : ℂ, ‖z‖ ^ 2 ∂ν) +
      ν.real Set.univ * (2 * matrixFrobeniusSq (X ω) / Fintype.card ι)) μ :=
    (integrable_const _).add (((hF.const_mul 2).div_const _).const_mul _)
  have hh := integrable_nonnegative_prod_of_integrable_fiber_bound μ ν hm (fun _ => sq_nonneg _)
    _ hB (ae_of_all _ hfib)
  refine ⟨hh.1, ?_⟩
  have hb := hh.2
  rw [integral_add (integrable_const _) (((hF.const_mul 2).div_const _).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_div, integral_const_mul] at hb
  exact hb

theorem real_square_eq_positive_negative (t : ℝ) : t ^ 2 = max 0 t ^ 2 + max 0 (-t) ^ 2 := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0)]
    ring
  · rw [max_eq_left (le_of_not_ge ht), max_eq_right (by linarith : 0 ≤ -t)]
    ring

theorem normalizedLogDet_local_square_integrable (A : Matrix ι ι ℂ)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (fun z => normalizedLogDet A z ^ 2) s := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hm : Measurable (fun z => max 0 (normalizedLogDet A z) ^ 2) := by
    have hT : Measurable (fun z : ℂ => (A, z)) := measurable_const.prodMk measurable_id
    have hh := (normalizedLogDet_joint_measurable (ι := ι)).comp hT
    simpa only [Function.comp_def] using! (measurable_const.max hh).pow_const 2
  have hp : IntegrableOn (fun z => max 0 (normalizedLogDet A z) ^ 2) s := by
    apply ((hz2.const_mul 2).add (integrable_const (2 * matrixFrobeniusSq A / Fintype.card ι))).mono_nonneg
      hm.aestronglyMeasurable (ae_of_all _ (fun _ => sq_nonneg _))
    exact ae_of_all _ (fun z => positive_normalizedLogDet_square_le A z)
  have hn := (negative_normalizedLogDet_planar_square_bound A).1.mono_measure
    (Measure.restrict_le_self (s := s))
  have he : (fun z => normalizedLogDet A z ^ 2) =
      (fun z => max 0 (normalizedLogDet A z) ^ 2 + max 0 (-normalizedLogDet A z) ^ 2) := by
    funext z
    exact real_square_eq_positive_negative _
  rw [he]
  exact hp.add hn

theorem normalizedLogDet_local_integrable (A : Matrix ι ι ℂ)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (normalizedLogDet A) s := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hT : Measurable (fun z : ℂ => (A, z)) := measurable_const.prodMk measurable_id
  have hm : AEStronglyMeasurable (normalizedLogDet A) (volume.restrict s) := by
    simpa only [Function.comp_def] using! ((normalizedLogDet_joint_measurable (ι := ι)).comp hT).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hm).mpr
    (normalizedLogDet_local_square_integrable A s hs hz2)).integrable (by norm_num)

theorem random_normalizedLogDet_local_square_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hF : Integrable (fun ω => matrixFrobeniusSq (X ω)) μ)
    (s : Set ℂ) (hs : volume s ≠ ∞)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun p : Ω × ℂ => normalizedLogDet (X p.1) p.2 ^ 2) (μ.prod (volume.restrict s)) ∧
      (∫ p : Ω × ℂ, normalizedLogDet (X p.1) p.2 ^ 2 ∂μ.prod (volume.restrict s)) ≤
        2 * Real.pi + 2 * (∫ z in s, ‖z‖ ^ 2) +
          volume.real s * (2 * (∫ ω, matrixFrobeniusSq (X ω) ∂μ) / Fintype.card ι) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hp := random_positive_normalizedLogDet_square_bound μ X hX hF (volume.restrict s) hz2
  have hn := random_negative_normalizedLogDet_square_bound μ X hX s
  have he : (fun p : Ω × ℂ => normalizedLogDet (X p.1) p.2 ^ 2) =
      (fun p => max 0 (normalizedLogDet (X p.1) p.2) ^ 2 + max 0 (-normalizedLogDet (X p.1) p.2) ^ 2) := by
    funext p
    exact real_square_eq_positive_negative _
  rw [he]
  refine ⟨hp.1.add hn.1, ?_⟩
  rw [integral_add hp.1 hn.1]
  have hh := add_le_add hp.2 hn.2
  rw [Measure.real, Measure.restrict_apply_univ] at hh
  dsimp only [Measure.real]
  linarith

end EllipticLaw
