module

public import EllipticLaw.Appendix.RegularizedHeightBounds

/-! # Continuity and integrability of the finite height trace -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedHeightTrace_continuous_matrix {η : ℝ} (hη : 0 < η) :
    Continuous (fun A : Matrix ι ι ℂ => regularizedHeightTrace A η) := by
  apply continuous_iff_continuousAt.mpr
  intro A
  have hdet : (regularizedGram A η).det ≠ 0 :=
    norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne'
  have hi : ContinuousAt (fun B : Matrix ι ι ℂ => B⁻¹) (regularizedGram A η) :=
    continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet))
  have hg : ContinuousAt (fun B : Matrix ι ι ℂ => regularizedGram B η) A :=
    (contDiff_regularizedGram (ι := ι) 0 η).continuous.continuousAt
  have hInv : ContinuousAt (fun B : Matrix ι ι ℂ => (regularizedGram B η)⁻¹) A :=
    hi.comp_of_eq hg rfl
  unfold regularizedHeightTrace Matrix.trace Matrix.diag
  apply continuousAt_const.mul
  apply Complex.continuous_re.continuousAt.comp
  apply tendsto_finsetSum
  intro i _
  have hrow : ContinuousAt (fun B : Matrix ι ι ℂ => ((regularizedGram B η)⁻¹) i) A :=
    (continuous_apply i).continuousAt.comp_of_eq hInv rfl
  exact (continuous_apply i).continuousAt.comp_of_eq hrow rfl

theorem regularizedHeightTrace_continuous_height (A : Matrix ι ι ℂ) :
    ContinuousOn (regularizedHeightTrace A) (Set.Ioi (0:ℝ)) := by
  intro η hη
  have heq : regularizedHeightTrace A =ᶠ[nhds η] (fun t =>
      (∑ i, t/((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i+t^2)) /
        Fintype.card ι) := by
    filter_upwards [lt_mem_nhds hη] with t ht
    exact regularizedHeightTrace_eq_eigenvalue_sum A ht
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.congr_of_eventuallyEq _ heq
  apply ContinuousAt.div_const
  apply tendsto_finsetSum
  intro i _
  exact continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2))
    (add_pos_of_nonneg_of_pos ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)
      (sq_pos_of_pos hη)).ne'

theorem integrable_regularizedHeightTrace [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    {η : ℝ} (hη : 0 < η) : Integrable (fun w => regularizedHeightTrace (X w) η) μ := by
  apply (integrable_const (1/η)).mono'
    ((regularizedHeightTrace_continuous_matrix hη).measurable.comp hX).aestronglyMeasurable
  exact ae_of_all _ (fun w => by
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs,abs_of_nonneg (regularizedHeightTrace_nonneg (X w) hη)]
    exact regularizedHeightTrace_le_inv_height (X w) hη)

theorem integrable_regularizedLogDet [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hFrob : Integrable (fun w => matrixFrobeniusSq (X w)) μ)
    {η : ℝ} (hη : 0 < η) : Integrable (fun w => regularizedLogDet (X w) η) μ := by
  have hh : Integrable (fun w => regularizedLogDet (X w) η-Real.log η) μ := by
    apply (hFrob.div_const (2*Fintype.card ι*η^2)).mono'
      (((contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp hX).sub measurable_const).aestronglyMeasurable
    exact ae_of_all _ (fun w => by
      dsimp only [Function.comp_def, Pi.sub_apply]
      rw [Real.norm_eq_abs,abs_of_nonneg (regularizedLogDet_height_error (X w) hη).1]
      exact (regularizedLogDet_height_error (X w) hη).2)
  have ha := hh.add (integrable_const (Real.log η))
  convert! ha using 1
  ext w
  simp only [Pi.add_apply,sub_add_cancel]

end EllipticLaw
