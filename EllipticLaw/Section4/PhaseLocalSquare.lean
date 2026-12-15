module

public import EllipticLaw.Section4.PhaseCoefficientContinuity
public import EllipticLaw.Section4.PhaseLogMeasurability
public import EllipticLaw.Section4.ZeroMeasure
public import EllipticLaw.Appendix.RandomPotentialLocalL2
public import EllipticLaw.Appendix.CompactSpectralSupport

/-! # Local square bounds for phase-polynomial logarithms from their actual roots -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem zeroMeasure_integrable (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ)
    (f : ℂ → ℝ) : Integrable f (zeroMeasure w a Y) :=
  (multisetDiracMeasure_integrable (phasePolynomial w a Y).roots f).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))

theorem zeroMeasure_ae_root_norm_bound (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    ∀ᵐ z ∂zeroMeasure w a Y, ‖z‖ ≤ phaseRootRadius w a Y :=
  Measure.ae_smul_measure (ae_multisetDiracMeasure_of_mem _
    (fun z hz => phasePolynomial_root_norm_bound w a Y hz)) _

theorem normalizedPhaseLog_negative_square_bound (w : PermutationPhases ι)
    (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    Integrable (fun z : ℂ => max 0 (-normalizedPhaseLog w a Y z) ^ 2) volume ∧
      (∫ z : ℂ, max 0 (-normalizedPhaseLog w a Y z) ^ 2) ≤ 2 * Real.pi := by
  have hh := planar_averaged_negative_log_square_bound (zeroMeasure w a Y)
  have hN : Measurable (normalizedPhaseLog w a Y) :=
    (normalizedPhaseLog_joint_measurable w a).comp (measurable_const.prodMk measurable_id)
  have hb : ∀ᵐ z ∂(volume : Measure ℂ), max 0 (-normalizedPhaseLog w a Y z) ^ 2 ≤
      (∫ v, logCutoffGap 1 (z - v) ∂zeroMeasure w a Y) ^ 2 := by
    filter_upwards [ae_normalizedLogPolynomial_eq_zeroMeasure_potential w a Y] with z hz
    have hm : max 0 (-normalizedPhaseLog w a Y z) ≤
        ∫ v, logCutoffGap 1 (z - v) ∂zeroMeasure w a Y := by
      change max 0 (-(Real.log ‖(phasePolynomial w a Y).eval z‖ / Fintype.card ι)) ≤ _
      rw [hz]
      apply max_le (integral_nonneg (fun v => logCutoffGap_nonneg _ _))
      rw [← integral_neg]
      apply integral_mono (zeroMeasure_integrable w a Y _) (zeroMeasure_integrable w a Y _)
      intro v
      simpa only [logCutoffGap, Real.log_one, zero_sub] using! le_max_right 0 (-Real.log ‖z - v‖)
    exact pow_le_pow_left₀ (le_max_left _ _) hm 2
  have hi := hh.1.mono_nonneg ((measurable_const.max hN.neg).pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun _ => sq_nonneg _)) hb
  exact ⟨hi, (integral_mono_ae hi hh.1 hb).trans hh.2⟩

theorem normalizedPhaseLog_positive_square_bound (w : PermutationPhases ι)
    (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), max 0 (normalizedPhaseLog w a Y z) ^ 2 ≤
      2 * ‖z‖ ^ 2 + 2 * phaseRootRadius w a Y ^ 2 := by
  filter_upwards [ae_normalizedLogPolynomial_eq_zeroMeasure_potential w a Y] with z hz
  have hAvg : normalizedPhaseLog w a Y z ≤ ‖z‖ + phaseRootRadius w a Y := by
    change Real.log ‖(phasePolynomial w a Y).eval z‖ / Fintype.card ι ≤ _
    rw [hz]
    calc
      _ ≤ ∫ _ : ℂ, (‖z‖ + phaseRootRadius w a Y) ∂zeroMeasure w a Y := by
        apply integral_mono_ae (zeroMeasure_integrable w a Y _) (integrable_const _)
        filter_upwards [zeroMeasure_ae_root_norm_bound w a Y] with v hv
        exact (Real.log_le_self (norm_nonneg _)).trans
          ((norm_sub_le z v).trans (add_le_add (le_refl _) hv))
      _ = _ := by simp
  have hPos : max 0 (normalizedPhaseLog w a Y z) ≤ ‖z‖ + phaseRootRadius w a Y :=
    max_le (add_nonneg (norm_nonneg _) (phaseRootRadius_nonneg w a Y)) hAvg
  have hp := pow_le_pow_left₀ (le_max_left 0 _) hPos 2
  nlinarith [sq_nonneg (‖z‖ - phaseRootRadius w a Y)]

theorem normalizedPhaseLog_local_square_bound (w : PermutationPhases ι)
    (a : ι → ℂ) (Y : Matrix ι ι ℂ) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)]
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) E) :
    IntegrableOn (fun z => normalizedPhaseLog w a Y z ^ 2) E ∧
      (∫ z in E, normalizedPhaseLog w a Y z ^ 2) ≤
        2 * Real.pi + 2 * (∫ z in E, ‖z‖ ^ 2) +
          ((volume : Measure ℂ).restrict E).real Set.univ * (2 * phaseRootRadius w a Y ^ 2) := by
  let ν := (volume : Measure ℂ).restrict E
  have hN : Measurable (normalizedPhaseLog w a Y) :=
    (normalizedPhaseLog_joint_measurable w a).comp (measurable_const.prodMk measurable_id)
  have hMajor : Integrable (fun z : ℂ => 2 * ‖z‖ ^ 2 + 2 * phaseRootRadius w a Y ^ 2) ν :=
    (hz2.const_mul 2).add (integrable_const _)
  have hp : Integrable (fun z => max 0 (normalizedPhaseLog w a Y z) ^ 2) ν :=
    hMajor.mono_nonneg ((measurable_const.max hN).pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_restrict_of_ae (normalizedPhaseLog_positive_square_bound w a Y))
  have hn := normalizedPhaseLog_negative_square_bound w a Y
  have hnE := hn.1.mono_measure (Measure.restrict_le_self (s := E))
  have he : (fun z => normalizedPhaseLog w a Y z ^ 2) =
      (fun z => max 0 (normalizedPhaseLog w a Y z) ^ 2 + max 0 (-normalizedPhaseLog w a Y z) ^ 2) :=
    funext (fun z => real_square_eq_positive_negative _)
  have hi : Integrable (fun z => normalizedPhaseLog w a Y z ^ 2) ν := by
    rw [he]
    exact hp.add hnE
  refine ⟨hi, ?_⟩
  have hpb := integral_mono_ae hp hMajor (ae_restrict_of_ae (normalizedPhaseLog_positive_square_bound w a Y))
  have hnb := (integral_mono_measure (Measure.restrict_le_self (s := E))
    (ae_of_all _ (fun _ => sq_nonneg _)) hn.1).trans hn.2
  rw [he, integral_add hp hnE]
  rw [integral_add (hz2.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hpb
  linarith

end EllipticLaw.Section4
