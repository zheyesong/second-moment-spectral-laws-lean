module

public import EllipticLaw.Section4.EmpiricalPressureCriterion

/-! # A positive unit-mass density obtained from logarithmic disk smoothing -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diskPotentialDensity (ν : Measure ℂ) (R : ℝ) (z : ℂ) : ℝ :=
  ∫ w, normalizedDiskLogKernel R (w - z) ∂ν

theorem diskPotentialDensity_measurable (ν : Measure ℂ) [SFinite ν] (R : ℝ) :
    Measurable (diskPotentialDensity ν R) := by
  have hm : Measurable (fun p : ℂ × ℂ => normalizedDiskLogKernel R (p.1 - p.2)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem translated_normalizedDiskLogKernel_mass {R : ℝ} (hR : 0 < R) (w : ℂ) :
    (∫ z : ℂ, normalizedDiskLogKernel R (w - z)) = 1 := by
  calc
    _ = ∫ z : ℂ, normalizedDiskLogKernel R (z - w) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => normalizedDiskLogKernel_sub_comm R w z)
    _ = ∫ z : ℂ, normalizedDiskLogKernel R z := integral_sub_right_eq_self _ w
    _ = 1 := integral_normalizedDiskLogKernel hR

theorem diskPotentialDensity_kernel_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : ℂ × ℂ => normalizedDiskLogKernel R (p.1 - p.2)) (ν.prod (volume : Measure ℂ)) := by
  have hm : Measurable (fun p : ℂ × ℂ => normalizedDiskLogKernel R (p.1 - p.2)) := by fun_prop
  have hOuter : Integrable (fun w : ℂ => ∫ z : ℂ, ‖normalizedDiskLogKernel R (w - z)‖) ν := by
    have he : (fun w : ℂ => ∫ z : ℂ, ‖normalizedDiskLogKernel R (w - z)‖) = fun _ => (1 : ℝ) := by
      funext w
      simp only [Real.norm_eq_abs]
      exact integral_abs_translated_normalizedDiskLogKernel hR w
    rw [he]
    exact integrable_const 1
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all ν (translated_normalizedDiskLogKernel_integrable hR), hOuter⟩

theorem diskPotentialDensity_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) : Integrable (diskPotentialDensity ν R) (volume : Measure ℂ) :=
  (diskPotentialDensity_kernel_integrable ν hR).integral_prod_right

theorem ae_diskPotentialDensity_nonneg (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) : ∀ᵐ z ∂(volume : Measure ℂ), 0 ≤ diskPotentialDensity ν R z := by
  filter_upwards [ae_measure_log_kernel_off_diagonal ν] with z hz
  apply integral_nonneg_of_ae
  filter_upwards [hz] with w hw
  have hNe : w - z ≠ 0 := by
    intro he
    exact hw (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)
  exact mul_nonneg (by positivity : 0 ≤ 4 / (Real.pi * R ^ 2))
    (diskLogSmoothingKernel_nonneg_off_zero hR hNe)

theorem integral_diskPotentialDensity (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) : (∫ z : ℂ, diskPotentialDensity ν R z) = 1 := by
  unfold diskPotentialDensity
  rw [← integral_integral_swap (diskPotentialDensity_kernel_integrable ν hR)]
  simp_rw [translated_normalizedDiskLogKernel_mass hR]
  simp

def diskPotentialMeasure (ν : Measure ℂ) (R : ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (diskPotentialDensity ν R z))

theorem diskPotentialMeasure_probability (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (diskPotentialMeasure ν R) := by
  constructor
  unfold diskPotentialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (diskPotentialDensity_integrable ν hR) (ae_diskPotentialDensity_nonneg ν hR),
    integral_diskPotentialDensity ν hR, ENNReal.ofReal_one]

def diskPotentialProbabilityMeasure (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 < R) : ProbabilityMeasure ℂ :=
  ⟨diskPotentialMeasure ν R, diskPotentialMeasure_probability ν hR⟩

theorem diskPotentialDensity_eq_potential_difference_ae (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {R : ℝ} (hR : 0 < R) :
    diskPotentialDensity ν R =ᵐ[(volume : Measure ℂ)]
      (fun z => (4 / (Real.pi * R ^ 2)) * (diskAverage R (measureLogPotential ν) z - measureLogPotential ν z)) := by
  filter_upwards [logmoment_measure_log_integrable_ae ν hLog] with z hz
  exact logmoment_measure_log_smoothing_identity ν hLog hR z hz

end EllipticLaw.Section4
