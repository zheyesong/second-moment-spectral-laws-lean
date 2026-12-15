module

public import EllipticLaw.Appendix.RegularizedHeightContinuity

/-! # Expected finite-matrix regularized potentials and height traces

Only a finite Frobenius second moment is needed to differentiate the expected
potential. The height trace is continuous and uniformly bounded by `1/η`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {Ω : Type*} [MeasurableSpace Ω]

def expectedRegularizedPotential (μ : Measure Ω) (X : Ω → Matrix ι ι ℂ) (η : ℝ) : ℝ :=
  ∫ w, regularizedLogDet (X w) η ∂μ

def expectedRegularizedHeightTrace (μ : Measure Ω) (X : Ω → Matrix ι ι ℂ) (η : ℝ) : ℝ :=
  ∫ w, regularizedHeightTrace (X w) η ∂μ

theorem regularizedHeightTrace_local_bound (X : Ω → Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (w : Ω) (t : ℝ) (ht : η/2 < t) : ‖regularizedHeightTrace (X w) t‖ ≤ 2/η := by
  have ht0 : 0 < t := (half_pos hη).trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (regularizedHeightTrace_nonneg (X w) ht0)]
  have hh := (regularizedHeightTrace_le_inv_height (X w) ht0).trans
    (one_div_le_one_div_of_le (half_pos hη) ht.le)
  convert hh using 1
  ring

theorem hasDerivAt_expectedRegularizedPotential (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hFrob : Integrable (fun w => matrixFrobeniusSq (X w)) μ)
    {η : ℝ} (hη : 0 < η) :
    HasDerivAt (expectedRegularizedPotential μ X) (expectedRegularizedHeightTrace μ X η) η := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (s := Set.Ioi (η/2)) (F := fun t w => regularizedLogDet (X w) t)
    (F' := fun t w => regularizedHeightTrace (X w) t) (bound := fun _ => 2/η)
    (Ioi_mem_nhds (by linarith)) _ (integrable_regularizedLogDet μ X hX hFrob hη)
    (((regularizedHeightTrace_continuous_matrix hη).measurable.comp hX).aestronglyMeasurable)
    (ae_of_all _ (fun w t ht => regularizedHeightTrace_local_bound X hη w t ht))
    (integrable_const _) (ae_of_all _ (fun w t ht =>
      hasDerivAt_regularizedLogDet_height (X w) ((half_pos hη).trans ht)))).2
  filter_upwards [lt_mem_nhds hη] with t ht
  exact ((contDiff_regularizedLogDet (ι := ι) 0 ht).continuous.measurable.comp hX).aestronglyMeasurable

theorem expectedRegularizedHeightTrace_continuousOn (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X) :
    ContinuousOn (expectedRegularizedHeightTrace μ X) (Set.Ioi (0:ℝ)) := by
  intro η hη
  apply ContinuousAt.continuousWithinAt
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ : Ω => 2/η)
  · filter_upwards [lt_mem_nhds hη] with t ht
    exact ((regularizedHeightTrace_continuous_matrix ht).measurable.comp hX).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (by linarith [show 0 < η from hη] : η/2 < η)] with t ht
    exact ae_of_all _ (fun w => regularizedHeightTrace_local_bound X hη w t ht)
  · exact integrable_const _
  · exact ae_of_all _ (fun w =>
      (regularizedHeightTrace_continuous_height (X w)).continuousAt (isOpen_Ioi.mem_nhds hη))

theorem expectedRegularizedHeightTrace_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X) {η : ℝ} (hη : 0 < η) :
    0 ≤ expectedRegularizedHeightTrace μ X η ∧ expectedRegularizedHeightTrace μ X η ≤ 1/η := by
  refine ⟨integral_nonneg (fun w => regularizedHeightTrace_nonneg (X w) hη),?_⟩
  have hh := integral_mono (integrable_regularizedHeightTrace μ X hX hη) (integrable_const (1/η))
    (fun w => regularizedHeightTrace_le_inv_height (X w) hη)
  simpa only [integral_const, probReal_univ, one_smul] using! hh

theorem expectedRegularizedPotential_height_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hFrob : Integrable (fun w => matrixFrobeniusSq (X w)) μ)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ expectedRegularizedPotential μ X η-Real.log η ∧
      expectedRegularizedPotential μ X η-Real.log η ≤
        (∫ w, matrixFrobeniusSq (X w) ∂μ)/(2*Fintype.card ι*η^2) := by
  have hInt := integrable_regularizedLogDet μ X hX hFrob hη
  have hlow : (0:ℝ) ≤ ∫ w, regularizedLogDet (X w) η-Real.log η ∂μ :=
    integral_nonneg (fun w => (regularizedLogDet_height_error (X w) hη).1)
  have hhigh := integral_mono (hInt.sub (integrable_const (Real.log η)))
    (hFrob.div_const (2*Fintype.card ι*η^2)) (fun w => (regularizedLogDet_height_error (X w) hη).2)
  dsimp only [Pi.sub_apply] at hhigh
  rw [integral_sub hInt (integrable_const _),integral_const,probReal_univ,one_smul] at hlow hhigh
  rw [integral_div] at hhigh
  exact ⟨hlow,hhigh⟩

end EllipticLaw
