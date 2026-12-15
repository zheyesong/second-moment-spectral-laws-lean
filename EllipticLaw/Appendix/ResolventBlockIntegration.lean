module

public import EllipticLaw.Appendix.ResolventPerturbation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Approximate integration by parts from an independent bounded block

For a centered scalar label `a` and a Hermitian block perturbation `W`, the
covariance matrix is `C = E[a W]`. The expectation error is at most
`3 A B^2 / Im(ξ)^3` when `|a| ≤ A` and `‖W‖ ≤ B`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

theorem bounded_resolvent_block_removed (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (W : Ω → Matrix ι ι ℂ) (hWm : AEStronglyMeasurable W μ)
    (hW : ∀ x, (W x).IsHermitian) (a : Ω → ℂ)
    (ham : AEStronglyMeasurable a μ) (ha0 : (∫ x, a x ∂μ) = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ A) (hbound : ∀ᵐ x ∂μ, ‖W x‖ ≤ B)
    {ξ : ℂ} (hξ : 0 < ξ.im)
    (hRm : AEStronglyMeasurable (fun x => hermitianResolvent (H+W x) ξ) μ) :
    ‖(∫ x, a x • hermitianResolvent (H+W x) ξ ∂μ) +
      hermitianResolvent H ξ*(∫ x, a x • W x ∂μ)*hermitianResolvent H ξ‖ ≤
      A*B^2/ξ.im^3 := by
  let T := hermitianResolvent H ξ
  let R := fun x => hermitianResolvent (H+W x) ξ
  have hR : ∀ x, ‖R x‖ ≤ 1/ξ.im := fun x =>
    hermitianResolvent_norm_le _ (hH.add (hW x)) hξ
  have hAWbound : ∀ᵐ x ∂μ, ‖a x • W x‖ ≤ A*B := by
    filter_upwards [ha,hbound] with x hx hy
    rw [norm_smul]
    exact mul_le_mul hx hy (norm_nonneg _) hA
  have hAW : Integrable (fun x => a x • W x) μ :=
    (integrable_const (A*B)).mono' (ham.smul hWm) hAWbound
  have hAR : Integrable (fun x => a x • R x) μ := by
    apply (integrable_const (A/ξ.im)).mono' (ham.smul hRm)
    filter_upwards [ha] with x hx
    change ‖a x • R x‖ ≤ A/ξ.im
    rw [norm_smul]
    exact (mul_le_mul hx (hR x) (norm_nonneg _) hA).trans_eq (by ring)
  have haint : Integrable a μ := (integrable_const A).mono' ham ha
  have hAT : Integrable (fun x => a x • T) μ := haint.smul_const T
  let L := ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) T T
  have hL : (fun x => L (a x • W x)) = (fun x => a x • (T*W x*T)) := by
    funext x
    simp only [L,ContinuousLinearMap.mulLeftRight_apply,Matrix.mul_smul,Matrix.smul_mul]
  have hATWT : Integrable (fun x => a x • (T*W x*T)) μ := by
    rw [← hL]
    exact L.integrable_comp hAW
  have hcov : (∫ x, a x • (T*W x*T) ∂μ) = T*(∫ x, a x • W x ∂μ)*T := by
    rw [← hL]
    exact L.integral_comp_comm hAW
  have heq : (∫ x, a x • (R x-T+T*W x*T) ∂μ) =
      (∫ x, a x • R x ∂μ)+T*(∫ x, a x • W x ∂μ)*T := by
    simp_rw [smul_add,smul_sub]
    have hh := integral_add (hAR.sub hAT) hATWT
    dsimp only [Pi.sub_apply] at hh
    rw [hh,integral_sub hAR hAT,integral_smul_const,ha0,zero_smul,sub_zero,hcov]
  rw [← heq]
  have hb : ∀ᵐ x ∂μ, ‖a x • (R x-T+T*W x*T)‖ ≤ A*B^2/ξ.im^3 := by
    filter_upwards [ha,hbound] with x hx hy
    rw [norm_smul]
    have hh := hermitianResolvent_quadratic_bound H (W x) hH (hW x) hξ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have hh' := hh.trans (div_le_div_of_nonneg_right hsq (by positivity))
    exact (mul_le_mul hx hh' (norm_nonneg _) hA).trans_eq (by ring)
  simpa using! norm_integral_le_of_norm_le_const hb

theorem bounded_resolvent_block_integration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (W : Ω → Matrix ι ι ℂ) (hWm : AEStronglyMeasurable W μ)
    (hW : ∀ x, (W x).IsHermitian) (a : Ω → ℂ)
    (ham : AEStronglyMeasurable a μ) (ha0 : (∫ x, a x ∂μ) = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ A) (hbound : ∀ᵐ x ∂μ, ‖W x‖ ≤ B)
    {ξ : ℂ} (hξ : 0 < ξ.im)
    (hRm : AEStronglyMeasurable (fun x => hermitianResolvent (H+W x) ξ) μ) :
    ‖(∫ x, a x • hermitianResolvent (H+W x) ξ ∂μ) +
      (∫ x, hermitianResolvent (H+W x) ξ*(∫ y, a y • W y ∂μ)*
        hermitianResolvent (H+W x) ξ ∂μ)‖ ≤ 3*A*B^2/ξ.im^3 := by
  let C := ∫ x, a x • W x ∂μ
  let T := hermitianResolvent H ξ
  let R := fun x => hermitianResolvent (H+W x) ξ
  have hC : ‖C‖ ≤ A*B := by
    have hb : ∀ᵐ x ∂μ, ‖a x • W x‖ ≤ A*B := by
      filter_upwards [ha,hbound] with x hx hy
      rw [norm_smul]
      exact mul_le_mul hx hy (norm_nonneg _) hA
    simpa using! norm_integral_le_of_norm_le_const hb
  have hR : ∀ x, ‖R x‖ ≤ 1/ξ.im := fun x =>
    hermitianResolvent_norm_le _ (hH.add (hW x)) hξ
  have hRCint : Integrable (fun x => R x*C*R x) μ := by
    apply (integrable_const (‖C‖/ξ.im^2)).mono' ((hRm.mul aestronglyMeasurable_const).mul hRm)
    apply ae_of_all
    intro x
    calc
      _ ≤ ‖R x‖*‖C‖*‖R x‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1/ξ.im)*‖C‖*(1/ξ.im) := by gcongr <;> exact hR x
      _ = _ := by ring
  have hdiff : ‖(∫ x, R x*C*R x ∂μ)-T*C*T‖ ≤ 2*A*B^2/ξ.im^3 := by
    have hc : (∫ _ : Ω, T*C*T ∂μ) = T*C*T := by simp
    rw [← hc,← integral_sub hRCint (integrable_const (T*C*T))]
    have hb : ∀ᵐ x ∂μ, ‖R x*C*R x-T*C*T‖ ≤ 2*A*B^2/ξ.im^3 := by
      filter_upwards [hbound] with x hx
      have hh := hermitianResolvent_sandwich_perturbation H (W x) C hH (hW x) hξ
      calc
        _ ≤ 2*‖C‖*‖W x‖/ξ.im^3 := hh
        _ ≤ 2*(A*B)*B/ξ.im^3 := by gcongr
        _ = _ := by ring
    simpa using! norm_integral_le_of_norm_le_const hb
  have hbase := bounded_resolvent_block_removed μ H hH W hWm hW a ham ha0 hA hB ha hbound hξ hRm
  have heq : (∫ x, a x • R x ∂μ)+(∫ x, R x*C*R x ∂μ) =
      ((∫ x, a x • R x ∂μ)+T*C*T)+((∫ x, R x*C*R x ∂μ)-T*C*T) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hbase hdiff).trans_eq (by ring))

end EllipticLaw
