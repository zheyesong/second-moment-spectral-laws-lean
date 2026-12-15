module

public import EllipticLaw.Section4.DiniPower

/-! # The common Dini envelope and its vanishing at the origin -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diniEnvelope (μ : Measure ℂ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, concentrationFunction μ r / r

@[simp] theorem diniEnvelope_zero (μ : Measure ℂ) : diniEnvelope μ 0 = 0 := by simp [diniEnvelope]

theorem diniEnvelope_nonneg (μ : Measure ℂ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ diniEnvelope μ t := by
  rw [diniEnvelope, intervalIntegral.integral_of_le ht]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact div_nonneg (concentrationFunction_nonneg μ r) hr.1.le

theorem dini_integrand_intervalIntegrable (μ : Measure ℂ) (h : HasDiniSmallBall μ) :
    IntervalIntegrable (fun r : ℝ => concentrationFunction μ r / r) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr h

theorem diniEnvelope_continuousOn (μ : Measure ℂ) (h : HasDiniSmallBall μ) :
    ContinuousOn (diniEnvelope μ) (Set.Icc (0 : ℝ) 1) := by
  have hh := intervalIntegral.continuousOn_primitive_interval'
    (dini_integrand_intervalIntegrable μ h) (a := 0) (by simp : (0 : ℝ) ∈ Set.uIcc 0 1)
  simpa only [diniEnvelope, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using! hh

theorem diniEnvelope_tendsto_zero (μ : Measure ℂ) (h : HasDiniSmallBall μ)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (hlim : Tendsto t atTop (nhds 0)) :
    Tendsto (fun n => diniEnvelope μ (t n)) atTop (nhds 0) := by
  have hc := (diniEnvelope_continuousOn μ h).continuousWithinAt (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
  have hl : Tendsto t atTop (nhdsWithin (0 : ℝ) (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall ht⟩
  simpa only [diniEnvelope_zero, Function.comp_def] using! hc.tendsto.comp hl

end EllipticLaw.Section4
