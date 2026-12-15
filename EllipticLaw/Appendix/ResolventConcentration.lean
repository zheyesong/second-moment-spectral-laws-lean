module

public import EllipticLaw.Appendix.ResolventObservableGradient
public import EllipticLaw.Appendix.LogSobolevConcentration
public import EllipticLaw.Appendix.FourthMomentMeanDeviation

/-! # Mean fluctuations of Hermitian resolvent entries

A squared Euclidean gradient bound and log-Sobolev concentration give a
first absolute moment estimate, uniformly in the size of the matrix.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def resolventConcentrationConstant (C : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (12 * Real.exp (1/2) * C^2))

theorem HasLogSobolev.centered_meanDeviation_square_gradient {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C G : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F) (hG : 0 ≤ G)
    (hgrad : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖^2 ≤ G) :
    (∫ x, |F x - ∫ y, F y ∂μ| ∂μ) ≤
      resolventConcentrationConstant C * Real.sqrt G := by
  have hL : ∀ᵐ x ∂μ, ‖fderiv ℝ F x‖ ≤ Real.sqrt G := by
    filter_upwards [hgrad] with x hx
    exact (Real.le_sqrt (norm_nonneg _) hG).mpr hx
  have h4 := hLSI.centered_fourthMoment μ hs hF hL
  have hp : (Real.sqrt G)^4 = G^2 := by
    calc
      _ = ((Real.sqrt G)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hG]
  rw [hp] at h4
  have hcont : Continuous (fun x => F x - ∫ y, F y ∂μ) :=
    hF.continuous.sub continuous_const
  exact integral_abs_le_dimension_fourth_root μ
    (continuous_integrable_of_ae_norm_le μ hs hcont)
    (continuous_integrable_of_ae_norm_le μ hs (hcont.pow 4))
    (by positivity) hG h4

theorem complex_reCLM_norm_le_one : ‖Complex.reCLM‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  simpa only [one_mul,Real.norm_eq_abs,Complex.reCLM_apply] using Complex.abs_re_le_norm z

theorem complex_imCLM_norm_le_one : ‖Complex.imCLM‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  simpa only [one_mul,Real.norm_eq_abs,Complex.imCLM_apply] using Complex.abs_im_le_norm z

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem resolvent_entry_meanDeviation {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C K ε : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    (H : Coordinates d → Matrix ι ι ℂ) (hH : ContDiff ℝ 1 H)
    (hHerm : ∀ x, (H x).IsHermitian) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : ι) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hinput : ∀ x v : Coordinates d,
      matrixFrobeniusSq (fderiv ℝ H x v) ≤ K*ε*‖v‖^2) :
    (∫ x, ‖hermitianResolvent (H x) ξ i j -
        ∫ y, hermitianResolvent (H y) ξ i j ∂μ‖ ∂μ) ≤
      2 * resolventConcentrationConstant C * Real.sqrt (K*ε/ξ.im^4) := by
  let F : Coordinates d → ℂ := fun x => hermitianResolvent (H x) ξ i j
  have hFr := contDiff_resolventObservable H hH hHerm hξ.ne' i j Complex.reCLM
  have hFi := contDiff_resolventObservable H hH hHerm hξ.ne' i j Complex.imCLM
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hR := (contDiffAt_hermitianResolvent_matrix (H x) (hHerm x) hξ.ne' 1).comp x hH.contDiffAt
    have he := ((matrixEntryCLM i j).restrictScalars ℝ).contDiff.contDiffAt.comp x hR
    simpa only [F,Function.comp_def,matrixEntryCLM_apply,
      ContinuousLinearMap.coe_restrictScalars'] using! he.continuousAt
  have hFint : Integrable F μ := by
    apply (integrable_const (1/ξ.im : ℝ)).mono' hFc.aestronglyMeasurable
    apply ae_of_all
    intro x
    exact (matrix_entry_norm_le_operator _ i j).trans
      (hermitianResolvent_norm_le (H x) (hHerm x) hξ)
  have hr := hLSI.centered_meanDeviation_square_gradient μ hs hFr
    (show 0 ≤ K*ε/ξ.im^4 by positivity)
    (ae_of_all μ (fun x => resolventObservable_input_gradient_bound H hH hHerm hξ i j
      Complex.reCLM complex_reCLM_norm_le_one hK hε x (hinput x)))
  have hi := hLSI.centered_meanDeviation_square_gradient μ hs hFi
    (show 0 ≤ K*ε/ξ.im^4 by positivity)
    (ae_of_all μ (fun x => resolventObservable_input_gradient_bound H hH hHerm hξ i j
      Complex.imCLM complex_imCLM_norm_le_one hK hε x (hinput x)))
  have hri : (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re :=
    Complex.reCLM.integral_comp_comm hFint
  have hii : (∫ x, (F x).im ∂μ) = (∫ x, F x ∂μ).im :=
    Complex.imCLM.integral_comp_comm hFint
  change (∫ x, |(F x).re - ∫ y, (F y).re ∂μ| ∂μ) ≤ _ at hr
  change (∫ x, |(F x).im - ∫ y, (F y).im ∂μ| ∂μ) ≤ _ at hi
  rw [hri] at hr
  rw [hii] at hi
  have hrc : Continuous (fun x => |(F x).re - (∫ y, F y ∂μ).re|) :=
    (hFr.continuous.sub continuous_const).abs
  have hic : Continuous (fun x => |(F x).im - (∫ y, F y ∂μ).im|) :=
    (hFi.continuous.sub continuous_const).abs
  have hnorm : (∫ x, ‖F x - ∫ y, F y ∂μ‖ ∂μ) ≤
      (∫ x, |(F x).re - (∫ y, F y ∂μ).re| ∂μ) +
      (∫ x, |(F x).im - (∫ y, F y ∂μ).im| ∂μ) := by
    rw [← integral_add (continuous_integrable_of_ae_norm_le μ hs hrc)
      (continuous_integrable_of_ae_norm_le μ hs hic)]
    apply integral_mono
      (continuous_integrable_of_ae_norm_le μ hs ((hFc.sub continuous_const).norm))
      ((continuous_integrable_of_ae_norm_le μ hs hrc).add
        (continuous_integrable_of_ae_norm_le μ hs hic))
    intro x
    simpa only [Complex.sub_re,Complex.sub_im,Pi.sub_apply,Pi.add_apply] using!
      Complex.norm_le_abs_re_add_abs_im (F x - ∫ y, F y ∂μ)
  exact hnorm.trans (by nlinarith)

end EllipticLaw
