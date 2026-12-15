module

public import EllipticLaw.Appendix.LogSobolevPerturbation
public import EllipticLaw.Appendix.AeEntropyTensorization

/-! # Tensorization of the proved C1 logarithmic Sobolev inequality -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem product_ae_norm_bounded {n m : ℕ}
    {μ : Measure (Coordinates n)} {ν : Measure (Coordinates m)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B : ℝ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ A) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ B) :
    ∀ᵐ p ∂μ.prod ν, ‖p‖ ≤ max A B := by
  have h1 := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hμ
  have h2 := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hν
  filter_upwards [h1, h2] with p hp1 hp2
  exact norm_prod_le_iff.mpr ⟨hp1.trans (le_max_left _ _), hp2.trans (le_max_right _ _)⟩

def productGradientLeft {n m : ℕ} (F : Coordinates n × Coordinates m → ℝ)
    (p : Coordinates n × Coordinates m) : Coordinates n →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (Coordinates n) (Coordinates m))

def productGradientRight {n m : ℕ} (F : Coordinates n × Coordinates m → ℝ)
    (p : Coordinates n × Coordinates m) : Coordinates m →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ (Coordinates n) (Coordinates m))

theorem productGradientLeft_eq {n m : ℕ} {F : Coordinates n × Coordinates m → ℝ}
    (hF : ContDiff ℝ 1 F) (p : Coordinates n × Coordinates m) :
    productGradientLeft F p = fderiv ℝ (fun x => F (x, p.2)) p.1 := by
  have hD : HasFDerivAt (fun x : Coordinates n => (x, p.2))
      (ContinuousLinearMap.inl ℝ (Coordinates n) (Coordinates m)) p.1 := by
    simpa using! (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact ((hF.differentiable (by norm_num) p).hasFDerivAt.comp p.1 hD).fderiv.symm

theorem productGradientRight_eq {n m : ℕ} {F : Coordinates n × Coordinates m → ℝ}
    (hF : ContDiff ℝ 1 F) (p : Coordinates n × Coordinates m) :
    productGradientRight F p = fderiv ℝ (fun y => F (p.1, y)) p.2 := by
  have hD : HasFDerivAt (fun y : Coordinates m => (p.1, y))
      (ContinuousLinearMap.inr ℝ (Coordinates n) (Coordinates m)) p.2 := by
    simpa using! (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact ((hF.differentiable (by norm_num) p).hasFDerivAt.comp p.2 hD).fderiv.symm

theorem product_logSobolev {n m : ℕ}
    (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B C D : ℝ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ A) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ B)
    (hLSμ : HasLogSobolev μ C) (hLSν : HasLogSobolev ν D)
    {F : Coordinates n × Coordinates m → ℝ} (hF : ContDiff ℝ 1 F) :
    functionalEntropy (μ.prod ν) (fun p => F p ^ 2) ≤
      C * (∫ p, ‖productGradientLeft F p‖ ^ 2 ∂μ.prod ν) +
        D * ∫ p, ‖productGradientRight F p‖ ^ 2 ∂μ.prod ν := by
  have hs := product_ae_norm_bounded hμ hν
  obtain ⟨M, hM0, hM⟩ := continuous_ae_abs_bounded_of_ae_norm_le (μ.prod ν) hs hF.continuous
  have hG : Measurable (fun p => F p ^ 2) := (hF.continuous.pow 2).measurable
  have hGn : ∀ p, 0 ≤ F p ^ 2 := fun _ => sq_nonneg _
  have hGb : ∀ᵐ p ∂μ.prod ν, F p ^ 2 ≤ M ^ 2 := hM.mono (fun p hp => by
    nlinarith [sq_abs (F p), abs_nonneg (F p)])
  have htensor := entropy_tensorization_two_ae_bounded μ ν hG (sq_nonneg M) hGn hGb
  have hcond1 := conditionalEntropy_integrable_ae_bounded μ ν hG (sq_nonneg M) hGn hGb
  have hswap : ∀ᵐ p ∂ν.prod μ, F p.swap ^ 2 ≤ M ^ 2 :=
    (measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hGb
  have hcond2 := conditionalEntropy_integrable_ae_bounded ν μ (hG.comp measurable_swap)
    (sq_nonneg M) (fun p => hGn p.swap) hswap
  have hEL : Continuous (fun p => ‖productGradientLeft F p‖ ^ 2) := by
    exact ((hF.continuous_fderiv (by norm_num)).clm_comp continuous_const).norm.pow 2
  have hER : Continuous (fun p => ‖productGradientRight F p‖ ^ 2) := by
    exact ((hF.continuous_fderiv (by norm_num)).clm_comp continuous_const).norm.pow 2
  have hiL := continuous_integrable_of_ae_norm_le (μ.prod ν) hs hEL
  have hiR := continuous_integrable_of_ae_norm_le (μ.prod ν) hs hER
  have hfirst : ∀ y, functionalEntropy μ (fun x => F (x, y) ^ 2) ≤
      C * ∫ x, ‖productGradientLeft F (x, y)‖ ^ 2 ∂μ := by
    intro y
    have hh := hLSμ.2 (fun x => F (x, y)) (hF.comp (contDiff_id.prodMk contDiff_const))
    simpa only [productGradientLeft_eq hF] using hh
  have hsecond : ∀ x, functionalEntropy ν (fun y => F (x, y) ^ 2) ≤
      D * ∫ y, ‖productGradientRight F (x, y)‖ ^ 2 ∂ν := by
    intro x
    have hh := hLSν.2 (fun y => F (x, y)) (hF.comp (contDiff_const.prodMk contDiff_id))
    simpa only [productGradientRight_eq hF] using hh
  have hb1 := integral_mono hcond1 (hiR.integral_prod_left.const_mul D) hsecond
  have hb2 := integral_mono hcond2 (hiL.integral_prod_right.const_mul C) hfirst
  rw [integral_const_mul, ← integral_prod _ hiR] at hb1
  rw [integral_const_mul, ← integral_prod_symm _ hiL] at hb2
  simp only [Function.comp_def, Prod.swap_prod_mk] at hb2
  exact htensor.trans (by linarith)

end EllipticLaw
