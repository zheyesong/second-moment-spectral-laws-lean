module

public import EllipticLaw.Section4.SpectralLogDerivative
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Normalization at infinity of the actual CFC trace-log -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexOrder
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem log_square_shift_error_bounds {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) :
    0 ≤ Real.log (t + η^2) / 2 - Real.log η ∧
      Real.log (t + η^2) / 2 - Real.log η ≤ t / (2 * η^2) := by
  have hs : 0 < η^2 := sq_pos_of_pos hη
  have hsum : 0 < t + η^2 := add_pos_of_nonneg_of_pos ht hs
  have hlog : Real.log (η^2) = 2 * Real.log η := by rw [Real.log_pow]; norm_num
  have hlo := Real.log_le_log hs (le_add_of_nonneg_left ht)
  rw [hlog] at hlo
  have hhi := Real.log_le_sub_one_of_pos (div_pos hsum hs)
  rw [Real.log_div hsum.ne' hs.ne', hlog] at hhi
  have hr : (t + η^2) / η^2 - 1 = t / η^2 := by field_simp; ring
  rw [hr] at hhi
  constructor
  · linarith
  · have he : t / (2 * η^2) = (t / η^2) / 2 := by ring
    rw [he]
    linarith

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

theorem cfc_log_square_shift_error_bounds (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1)
    {X : A} (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    0 ≤ (φ (cfc Real.log (X + algebraMap ℝ A (η^2)))).re / 2 - Real.log η ∧
      (φ (cfc Real.log (X + algebraMap ℝ A (η^2)))).re / 2 - Real.log η ≤ ‖X‖ / (2 * η^2) := by
  let μ := cfcStateSpectralMeasure φ hX.isSelfAdjoint
  letI : IsProbabilityMeasure μ := cfcStateSpectralMeasure_probability φ hOne hX.isSelfAdjoint
  let f : spectrum ℝ X → ℝ := fun t => (t : ℝ)
  have hf : Continuous f := continuous_subtype_val
  have hf0 : ∀ t, 0 ≤ f t := fun t => spectrum_nonneg_of_nonneg hX t.property
  have hint := spectral_log_square_shift_integrable μ f hf hf0 hη
  have herr : Integrable (fun t => Real.log (f t + η^2) / 2 - Real.log η) μ :=
    (hint.div_const 2).sub (integrable_const _)
  have hIntegral : (∫ t, (Real.log (f t + η^2) / 2 - Real.log η) ∂μ) =
      (φ (cfc Real.log (X + algebraMap ℝ A (η^2)))).re / 2 - Real.log η := by
    rw [integral_sub (hint.div_const 2) (integrable_const _), integral_div,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [cfc_state_log_shift_integral φ hX (sq_pos_of_pos hη)]
  rw [← hIntegral]
  constructor
  · exact integral_nonneg (fun t => (log_square_shift_error_bounds (hf0 t) hη).1)
  · have hbound (t : spectrum ℝ X) :
        Real.log (f t + η^2) / 2 - Real.log η ≤ ‖X‖ / (2 * η^2) := by
      apply (log_square_shift_error_bounds (hf0 t) hη).2.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (le_abs_self (t : ℝ)).trans (spectrum.norm_le_norm_of_mem t.property)
    have h := integral_mono_ae herr (integrable_const (‖X‖ / (2 * η^2))) (Eventually.of_forall hbound)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

theorem cfc_log_square_shift_height_normalization (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1)
    {X : A} (hX : 0 ≤ X) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n)
    (hlim : Tendsto η atTop atTop) :
    Tendsto (fun n => (φ (cfc Real.log (X + algebraMap ℝ A ((η n)^2)))).re / 2 - Real.log (η n))
      atTop (nhds 0) := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hlim
  have hh := (hi.pow 2).const_mul (‖X‖ / 2)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at hh
  apply squeeze_zero (fun n => (cfc_log_square_shift_error_bounds φ hOne hX (hη n)).1)
    (fun n => ?_) hh
  simpa only [div_eq_mul_inv, inv_pow, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, Function.comp_apply] using
    (cfc_log_square_shift_error_bounds φ hOne hX (hη n)).2

end EllipticLaw.Section4
