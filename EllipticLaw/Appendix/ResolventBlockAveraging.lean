module

public import EllipticLaw.Appendix.ResolventBlockIntegration
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Averaging the block integration estimate over the independent environment -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype ι] [DecidableEq ι]

theorem bounded_matrix_products_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ℂ) (R : Ω → Matrix ι ι ℂ) (ham : AEStronglyMeasurable a μ)
    (hRm : AEStronglyMeasurable R μ) {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ A) (hR : ∀ x, ‖R x‖ ≤ t) (C : Matrix ι ι ℂ) :
    Integrable (fun x => a x • R x) μ ∧ Integrable (fun x => R x*C*R x) μ := by
  constructor
  · apply (integrable_const (A*t)).mono' (ham.smul hRm)
    filter_upwards [ha] with x hx
    change ‖a x • R x‖ ≤ A*t
    rw [norm_smul]
    exact mul_le_mul hx (hR x) (norm_nonneg _) hA
  · apply (integrable_const (t*‖C‖*t)).mono' ((hRm.mul aestronglyMeasurable_const).mul hRm)
    apply ae_of_all
    intro x
    change ‖R x*C*R x‖ ≤ t*‖C‖*t
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg C)))
      (hR x) (norm_nonneg _) (mul_nonneg ht (norm_nonneg C)))

theorem bounded_resolvent_block_averaged (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : Ω → Matrix ι ι ℂ) (hH : ∀ w, (H w).IsHermitian)
    (W : Ξ → Matrix ι ι ℂ) (hWm : AEStronglyMeasurable W ν)
    (hW : ∀ x, (W x).IsHermitian) (a : Ξ → ℂ)
    (ham : AEStronglyMeasurable a ν) (ha0 : (∫ x, a x ∂ν) = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂ν, ‖a x‖ ≤ A) (hbound : ∀ᵐ x ∂ν, ‖W x‖ ≤ B)
    {ξ : ℂ} (hξ : 0 < ξ.im)
    (hRm : AEStronglyMeasurable (fun p : Ω × Ξ => hermitianResolvent (H p.1+W p.2) ξ) (μ.prod ν))
    (hRmf : ∀ w, AEStronglyMeasurable (fun x => hermitianResolvent (H w+W x) ξ) ν) :
    let C := ∫ x, a x • W x ∂ν
    let R := fun p : Ω × Ξ => hermitianResolvent (H p.1+W p.2) ξ
    ‖(∫ p, a p.2 • R p ∂μ.prod ν)+(∫ p, R p*C*R p ∂μ.prod ν)‖ ≤
      3*A*B^2/ξ.im^3 := by
  intro C R
  have hR : ∀ p, ‖R p‖ ≤ 1/ξ.im := fun p =>
    hermitianResolvent_norm_le _ ((hH p.1).add (hW p.2)) hξ
  have hamP : AEStronglyMeasurable (fun p : Ω × Ξ => a p.2) (μ.prod ν) :=
    ham.comp_measurePreserving measurePreserving_snd
  have haP : ∀ᵐ p : Ω × Ξ ∂μ.prod ν, ‖a p.2‖ ≤ A :=
    measurePreserving_snd.quasiMeasurePreserving.ae ha
  have hprod := bounded_matrix_products_integrable (μ.prod ν) (fun p => a p.2) R
    hamP hRm hA (show 0 ≤ 1/ξ.im by positivity) haP hR C
  have hG : Integrable (fun p : Ω × Ξ => a p.2 • R p+R p*C*R p) (μ.prod ν) :=
    hprod.1.add hprod.2
  rw [← integral_add hprod.1 hprod.2,integral_prod _ hG]
  have hb : ∀ᵐ w ∂μ, ‖∫ x, a x • R (w,x)+R (w,x)*C*R (w,x) ∂ν‖ ≤
      3*A*B^2/ξ.im^3 := by
    apply ae_of_all
    intro w
    have hf := bounded_matrix_products_integrable ν a (fun x => R (w,x)) ham (hRmf w)
      hA (show 0 ≤ 1/ξ.im by positivity) ha (fun x => hR (w,x)) C
    rw [integral_add hf.1 hf.2]
    exact bounded_resolvent_block_integration ν (H w) (hH w) W hWm hW a ham ha0
      hA hB ha hbound hξ (hRmf w)
  simpa using! norm_integral_le_of_norm_le_const hb

end EllipticLaw
