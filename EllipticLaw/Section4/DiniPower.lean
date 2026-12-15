module

public import EllipticLaw.Section4.EntryLaw
public import EllipticLaw.Appendix.PowerSmallBall
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Power small balls imply precisely the planar Dini hypothesis -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem concentrationFunction_measurable (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measurable (concentrationFunction μ) := (concentrationFunction_monotone μ).measurable

theorem concentrationFunction_le_of_power (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {C β : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : ℂ, HasPowerSmallBall μ (fun z => z - w) C β)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : concentrationFunction μ t ≤ C * t ^ β := by
  apply ciSup_le
  intro w
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h w t ht ht1)
  simpa only [← measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg ht.le β))] using hh

theorem hasDiniSmallBall_of_power (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ w : ℂ, HasPowerSmallBall μ (fun z => z - w) C β) : HasDiniSmallBall μ := by
  have hp : IntegrableOn (fun t : ℝ => C * t ^ (β - 1)) (Set.Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)).const_mul C
  have hm : Measurable (fun t : ℝ => concentrationFunction μ t / t) :=
    (concentrationFunction_measurable μ).div measurable_id
  apply hp.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have hb := concentrationFunction_le_of_power μ hC h ht0 ht.2
  rw [Real.norm_of_nonneg (div_nonneg (concentrationFunction_nonneg μ t) ht0.le)]
  calc
    _ ≤ (C * t ^ β) / t := div_le_div_of_nonneg_right hb ht0.le
    _ = C * t ^ (β - 1) := by rw [Real.rpow_sub ht0, Real.rpow_one]; ring

def CenteredUnitLaw.withPowerSmallBall (L : CenteredUnitLaw) {C β : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ w : ℂ, HasPowerSmallBall L.law (fun z => z - w) C β) : EntryLaw where
  toCenteredUnitLaw := L
  dini := hasDiniSmallBall_of_power L.law hC hβ h

end EllipticLaw.Section4
