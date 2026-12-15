module

public import EllipticLaw.Section4.ThirdMultiplierAction
public import EllipticLaw.Section4.ComplexScalingLaw

/-! # Concentration, density, and support after third-moment cancellation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem thirdMultiplierAction_concentration (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    concentrationFunction (thirdMultiplierAction ν m) r ≤ concentrationFunction ν (2 * r) := by
  apply ciSup_le
  intro w
  let E : Set (ℝ × ℂ) := {p | ‖(p.1 : ℂ) * p.2 - w‖ ≤ r}
  have hE : MeasurableSet E := by unfold E; measurability
  have hsec : ∀ᵐ h ∂thirdMultiplierLaw m,
      ν (Prod.mk h ⁻¹' E) ≤ ENNReal.ofReal (concentrationFunction ν (2 * r)) := by
    filter_upwards [thirdMultiplier_norm_bounds m] with h hh
    have habs : 0 < |h| := by linarith [hh.1]
    have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp habs)
    change ν {z | ‖(h : ℂ) * z - w‖ ≤ r} ≤ _
    rw [complex_weighted_disk_preimage hC]
    refine (measure_le_ofReal_concentration ν _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    apply concentrationFunction_monotone ν
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_iff₀ habs).mpr
    nlinarith [hh.1]
  have hb : (thirdMultiplierAction ν m) {z | ‖z - w‖ ≤ r} ≤
      ENNReal.ofReal (concentrationFunction ν (2 * r)) := by
    rw [thirdMultiplierAction, Measure.map_apply (by fun_prop)
      (show MeasurableSet {z : ℂ | ‖z - w‖ ≤ r} by measurability)]
    change ((thirdMultiplierLaw m).prod ν) E ≤ _
    rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ _h, ENNReal.ofReal (concentrationFunction ν (2 * r)) ∂thirdMultiplierLaw m := lintegral_mono_ae hsec
      _ = _ := by simp
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [← Measure.real_def, ENNReal.toReal_ofReal (concentrationFunction_nonneg ν _)] using hh

theorem thirdMultiplierAction_density_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {D : ℝ≥0∞} (hD : ν ≤ D • (volume : Measure ℂ)) (m : ℕ) :
    thirdMultiplierAction ν m ≤ (4 * D) • (volume : Measure ℂ) := by
  apply Measure.le_iff.mpr
  intro A hA
  let E : Set (ℝ × ℂ) := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) ⁻¹' A
  have hE : MeasurableSet E := hA.preimage (by fun_prop)
  have hsec : ∀ᵐ h ∂thirdMultiplierLaw m, ν (Prod.mk h ⁻¹' E) ≤ (4 * D) * (volume : Measure ℂ) A := by
    filter_upwards [thirdMultiplier_norm_bounds m] with h hh
    have habs : 0 < |h| := by linarith [hh.1]
    have hn : h ≠ 0 := abs_pos.mp habs
    have hscale := real_scaled_complex_density_bound ν hD hn
    have hb := hscale A
    rw [Measure.map_apply (by fun_prop) hA, Measure.smul_apply, smul_eq_mul] at hb
    have hcoef : ENNReal.ofReal (|h ^ 2|⁻¹) ≤ 4 := by
      have hreal : |h ^ 2|⁻¹ ≤ (4 : ℝ) := by
        rw [abs_of_nonneg (sq_nonneg h), ← one_div]
        apply (div_le_iff₀ (sq_pos_of_ne_zero hn)).mpr
        nlinarith [sq_abs h, hh.1]
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by norm_num)
    refine hb.trans ?_
    calc
      _ ≤ (D * 4) * (volume : Measure ℂ) A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by positivity)) (by positivity)
      _ = _ := by ac_rfl
  rw [thirdMultiplierAction, Measure.map_apply (by fun_prop) hA]
  change ((thirdMultiplierLaw m).prod ν) E ≤ _
  rw [Measure.prod_apply hE, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∫⁻ _h, (4 * D) * (volume : Measure ℂ) A ∂thirdMultiplierLaw m := lintegral_mono_ae hsec
    _ = _ := by simp

theorem thirdMultiplierAction_norm_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ z ∂ν, ‖z‖ ≤ B) (m : ℕ) :
    ∀ᵐ z ∂thirdMultiplierAction ν m, ‖z‖ ≤ thirdMultiplierIndex m * thirdMultiplierScale m * B := by
  unfold thirdMultiplierAction
  apply (ae_map_iff (by fun_prop) (by measurability)).mpr
  have h₁ := (measurePreserving_fst (μ := thirdMultiplierLaw m) (ν := ν)).quasiMeasurePreserving.ae (thirdMultiplier_norm_bounds m)
  have h₂ := (measurePreserving_snd (μ := thirdMultiplierLaw m) (ν := ν)).quasiMeasurePreserving.ae hB
  filter_upwards [h₁, h₂] with p hp hq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hp.2 hq (norm_nonneg _) (mul_nonneg (thirdMultiplierIndex_pos m).le (thirdMultiplierScale_pos m).le)

end EllipticLaw.Section4
