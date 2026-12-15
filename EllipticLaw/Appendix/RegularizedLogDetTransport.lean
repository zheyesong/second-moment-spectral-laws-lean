module

public import EllipticLaw.Appendix.RegularizedGradientBound
public import EllipticLaw.Appendix.RegularizedHeightContinuity
public import EllipticLaw.Appendix.MixtureError
public import EllipticLaw.Moments
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Frobenius transport for the regularized logarithmic determinant -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem regularizedLogDet_sub_square_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    (regularizedLogDet B η-regularizedLogDet A η)^2 ≤
      matrixFrobeniusSq (B-A)/(4*η^2*Fintype.card ι) := by
  let H := B-A
  let G := matrixFrobeniusSq H/(4*η^2*Fintype.card ι)
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact div_nonneg (matrixFrobeniusSq_nonneg _) (by positivity)
  let f : ℝ → ℝ := fun t => regularizedLogDet (A+t • H) η
  let f' : ℝ → ℝ := fun t => fderiv ℝ (fun M : Matrix ι ι ℂ => regularizedLogDet M η) (A+t • H) H
  have hD (t : ℝ) : HasDerivAt f (f' t) t := by
    have hp : HasDerivAt (fun s : ℝ => A+s • H) H t := by
      simpa only [one_smul] using! ((hasDerivAt_id t).smul_const H).const_add A
    exact ((contDiff_regularizedLogDet (ι := ι) 1 hη).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hp
  have hbound (t : ℝ) : ‖f' t‖ ≤ Real.sqrt G := by
    apply (Real.le_sqrt (norm_nonneg _) hG).mpr
    exact fderiv_regularizedLogDet_direction_bound (A+t • H) H hη
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt) (fun t _ => hbound t)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.sq_sqrt hG] at hs
  simpa only [f,zero_smul,one_smul,add_zero,H,add_sub_cancel,Real.norm_eq_abs,sq_abs,G] using! hs

theorem expected_regularizedLogDet_transport {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Matrix ι ι ℂ)
    (hX : Measurable X) (hY : Measurable Y)
    (hiX : Integrable (fun w => matrixFrobeniusSq (X w)) μ)
    (hiY : Integrable (fun w => matrixFrobeniusSq (Y w)) μ)
    (hiD : Integrable (fun w => matrixFrobeniusSq (Y w-X w)) μ)
    {η : ℝ} (hη : 0 < η) :
    |(∫ w, regularizedLogDet (Y w) η ∂μ)-(∫ w, regularizedLogDet (X w) η ∂μ)| ≤
      Real.sqrt ((∫ w, matrixFrobeniusSq (Y w-X w) ∂μ)/(4*η^2*Fintype.card ι)) := by
  have hiR := (integrable_regularizedLogDet μ Y hY hiY hη).sub
    (integrable_regularizedLogDet μ X hX hiX hη)
  have hden : 0 < 4*η^2*(Fintype.card ι:ℝ) := by
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  have hiR2 : Integrable (fun w => (regularizedLogDet (Y w) η-regularizedLogDet (X w) η)^2) μ := by
    apply (hiD.div_const (4*η^2*Fintype.card ι)).mono_nonneg
    · exact (hiR.aestronglyMeasurable.pow 2)
    · exact ae_of_all _ (fun _ => sq_nonneg _)
    · exact ae_of_all _ (fun w => regularizedLogDet_sub_square_le (X w) (Y w) hη)
  have hs := integral_sq_le_integral_square hiR hiR2
  simp only [Pi.sub_apply] at hs
  have hb := integral_mono hiR2 (hiD.div_const (4*η^2*Fintype.card ι))
    (fun w => regularizedLogDet_sub_square_le (X w) (Y w) hη)
  rw [integral_div] at hb
  rw [integral_sub (integrable_regularizedLogDet μ Y hY hiY hη)
    (integrable_regularizedLogDet μ X hX hiX hη)] at hs
  apply (Real.le_sqrt (abs_nonneg _) (div_nonneg
    (integral_nonneg (fun w => matrixFrobeniusSq_nonneg _)) hden.le)).mpr
  rw [sq_abs]
  exact hs.trans hb

end EllipticLaw
