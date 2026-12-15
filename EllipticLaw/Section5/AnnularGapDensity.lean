module

public import EllipticLaw.Section5.AnnularGapSupport
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The area-density formula for the disk-annulus law

The inner disk is written with its boundary included; the boundary has zero area.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem annularGapProbabilityMeasure_split (α b : ℝ) :
    (annularGapProbabilityMeasure α b : Measure ℂ) =
      Measure.map (fun z : ℂ => (Real.sqrt α : ℂ) * z)
        ((circularProbabilityMeasure : Measure ℂ).restrict {z : ℂ | ‖z‖ ^ 2 ≤ b}) +
      (circularProbabilityMeasure : Measure ℂ).restrict {z : ℂ | b < ‖z‖ ^ 2} := by
  let μ : Measure ℂ := circularProbabilityMeasure
  let E := {z : ℂ | ‖z‖ ^ 2 ≤ b}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have h₁ : Measure.map (annularGapMap α b) (μ.restrict E) =
      Measure.map (fun z : ℂ => (Real.sqrt α : ℂ) * z) (μ.restrict E) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hE] with z hz
    exact if_pos hz
  have h₂ : Measure.map (annularGapMap α b) (μ.restrict Eᶜ) = μ.restrict Eᶜ := by
    calc
      _ = Measure.map id (μ.restrict Eᶜ) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem hE.compl] with z hz
        exact if_neg hz
      _ = _ := Measure.map_id
  have hEc : Eᶜ = {z : ℂ | b < ‖z‖ ^ 2} := by ext z; simp [E]
  change Measure.map (annularGapMap α b) μ = _
  calc
    _ = Measure.map (annularGapMap α b) (μ.restrict E + μ.restrict Eᶜ) :=
      congrArg (Measure.map (annularGapMap α b)) (Measure.restrict_add_restrict_compl hE).symm
    _ = _ := by rw [Measure.map_add _ _ (annularGapMap_measurable α b), h₁, h₂, hEc]

theorem map_sqrt_mul_complex_volume {α : ℝ} (hα : 0 < α) :
    Measure.map (fun z : ℂ => (Real.sqrt α : ℂ) * z) (volume : Measure ℂ) =
      ENNReal.ofReal α⁻¹ • volume := by
  have h := Measure.map_addHaar_smul (volume : Measure ℂ) (Real.sqrt_pos.mpr hα).ne'
  simpa only [Complex.finrank_real_complex, Real.sq_sqrt hα.le,
    abs_of_nonneg (inv_nonneg.mpr hα.le), Complex.real_smul] using h

theorem map_sqrt_mul_restricted_disk {α b : ℝ} (hα : 0 < α) :
    Measure.map (fun z : ℂ => (Real.sqrt α : ℂ) * z)
      ((volume : Measure ℂ).restrict {z : ℂ | ‖z‖ ^ 2 ≤ b}) =
      ENNReal.ofReal α⁻¹ • (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ ^ 2 ≤ α * b} := by
  have hPre : (fun z : ℂ => (Real.sqrt α : ℂ) * z) ⁻¹'
      {z : ℂ | ‖z‖ ^ 2 ≤ α * b} = {z : ℂ | ‖z‖ ^ 2 ≤ b} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg α), Real.sq_sqrt hα.le]
    exact mul_le_mul_iff_right₀ hα
  rw [← hPre, ← Measure.restrict_map (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const), map_sqrt_mul_complex_volume hα,
    Measure.restrict_smul]

theorem annularGapProbabilityMeasure_density {α b : ℝ}
    (hα : 0 < α) (hb1 : b < 1) :
    (annularGapProbabilityMeasure α b : Measure ℂ) =
      ENNReal.ofReal (1 / (Real.pi * α)) •
        (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ ^ 2 ≤ α * b} +
      ENNReal.ofReal (1 / Real.pi) •
        (volume : Measure ℂ).restrict {z : ℂ | b < ‖z‖ ^ 2 ∧ ‖z‖ < 1} := by
  have hSub : {z : ℂ | ‖z‖ ^ 2 ≤ b} ⊆ Metric.ball 0 1 := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right]
    change ‖z‖ ^ 2 ≤ b at hz
    nlinarith [norm_nonneg z]
  have hc : ((circularProbabilityMeasure : Measure ℂ)).restrict {z : ℂ | ‖z‖ ^ 2 ≤ b} =
      ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ ^ 2 ≤ b} := by
    change (diskProbabilityMeasure 1).restrict _ = _
    rw [diskProbabilityMeasure, Measure.restrict_smul, Measure.restrict_restrict_of_subset hSub]
    simp only [one_pow, mul_one, one_div, ENNReal.ofReal_inv_of_pos Real.pi_pos]
  have hd : ((circularProbabilityMeasure : Measure ℂ)).restrict {z : ℂ | b < ‖z‖ ^ 2} =
      ENNReal.ofReal (1 / Real.pi) •
        (volume : Measure ℂ).restrict {z : ℂ | b < ‖z‖ ^ 2 ∧ ‖z‖ < 1} := by
    change (diskProbabilityMeasure 1).restrict _ = _
    rw [diskProbabilityMeasure, Measure.restrict_smul,
      Measure.restrict_restrict (measurableSet_lt measurable_const (by fun_prop))]
    simp only [one_pow, mul_one, one_div, ENNReal.ofReal_inv_of_pos Real.pi_pos]
    congr 2
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
  rw [annularGapProbabilityMeasure_split, hc, hd,
    Measure.map_smul _ (by fun_prop), map_sqrt_mul_restricted_disk hα, smul_smul]
  congr 2
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)]
  congr 1
  ring

end EllipticLaw.Section5
