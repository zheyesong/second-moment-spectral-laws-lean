module

public import EllipticLaw.Appendix.FiberLogIntegrability
public import EllipticLaw.Appendix.TensorLp

/-! # Coefficient extraction and logarithmic integrability of a separable polynomial -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def weightedCoefficientScale {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, w i * ‖c i‖ ^ 2)

theorem weightedCoefficientScale_lower {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ι → ℂ) (i : ι) :
    Real.sqrt (w i) * ‖c i‖ ≤ weightedCoefficientScale w c := by
  have hsum : w i * ‖c i‖ ^ 2 ≤ ∑ j, w j * ‖c j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (sq_nonneg ‖c j‖)) (Finset.mem_univ i)
  have htot : 0 ≤ ∑ j, w j * ‖c j‖ ^ 2 := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
  have hscale := Real.sq_sqrt htot
  have hroot := Real.sq_sqrt (hw i)
  have hn := Real.sqrt_nonneg (∑ j, w j * ‖c j‖ ^ 2)
  have hp := mul_nonneg (Real.sqrt_nonneg (w i)) (norm_nonneg (c i))
  change Real.sqrt (w i) * ‖c i‖ ≤ Real.sqrt (∑ j, w j * ‖c j‖ ^ 2)
  nlinarith

theorem negativeLogScale_domination {M c : ℝ} {z : ℂ}
    (_hM : 0 < M) (hc : 0 < c) (hz : z ≠ 0) (hscale : c * ‖z‖ ≤ M) :
    max 0 (-Real.log M) ≤ logCutoffGap 1 z + max 0 (-Real.log c) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hh := Real.log_le_log (mul_pos hc hn) hscale
  rw [Real.log_mul hc.ne' hn.ne'] at hh
  simp only [logCutoffGap, Real.log_one, zero_sub]
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · linarith [le_max_right 0 (-Real.log ‖z‖), le_max_right 0 (-Real.log c)]

theorem integrable_logCutoffGap_of_log_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℂ} (hg : Measurable g)
    (hi : Integrable (fun x => Real.log ‖g x‖) μ) :
    Integrable (fun x => logCutoffGap 1 (g x)) μ := by
  apply hi.abs.mono_nonneg ((logCutoffGap_measurable 1).comp hg).aestronglyMeasurable
    (ae_of_all μ (fun x => logCutoffGap_nonneg 1 (g x)))
  apply ae_of_all
  intro x
  simp only [Function.comp_def, logCutoffGap, Real.log_one, zero_sub]
  exact max_le (abs_nonneg _) (neg_le_abs _)

theorem independent_product_memLp_two {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℂ} {g : Ξ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : Ω × Ξ => f p.1 * g p.2) 2 (μ.prod ν) := by
  have hsm := (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  apply (memLp_two_iff_integrable_sq_norm hsm).mpr
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using!
    (memLp_norm_square_integrable hf).mul_prod (memLp_norm_square_integrable hg)

theorem separable_sum_log_integrable_of_coefficient {Ω Ξ ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : ι → Ω → ℂ) (φ : ι → Ξ → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hg : ∀ i, Measurable (g i)) (hφ : ∀ i, Measurable (φ i))
    (hLg : ∀ i, MemLp (g i) 2 μ) (hLφ : ∀ i, MemLp (φ i) 2 ν)
    (i : ι) (hgi : ∀ᵐ x ∂μ, g i x ≠ 0) (hlog : Integrable (fun x => Real.log ‖g i x‖) μ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hSB : ∀ c : ι → ℂ, 0 < weightedCoefficientScale w c →
      HasPowerSmallBall ν (fun y => (∑ j, c j * φ j y) / (weightedCoefficientScale w c : ℂ)) C a) :
    (∀ᵐ p ∂μ.prod ν, (∑ j, g j p.1 * φ j p.2) ≠ 0) ∧
      Integrable (fun p => Real.log ‖∑ j, g j p.1 * φ j p.2‖) (μ.prod ν) := by
  let F : Ω × Ξ → ℂ := fun p => ∑ j, g j p.1 * φ j p.2
  let M : Ω → ℝ := fun x => weightedCoefficientScale w (fun j => g j x)
  have hFm : Measurable F := by
    apply Finset.measurable_sum
    intro j _
    exact ((hg j).comp measurable_fst).mul ((hφ j).comp measurable_snd)
  have hFL : MemLp F 2 (μ.prod ν) := by
    apply memLp_finsetSum
    intro j _
    exact independent_product_memLp_two (hLg j) (hLφ j)
  have hMm : Measurable M := by
    unfold M weightedCoefficientScale
    fun_prop
  have hMpos : ∀ᵐ x ∂μ, 0 < M x := by
    filter_upwards [hgi] with x hx
    exact (mul_pos (Real.sqrt_pos.mpr (hw i)) (norm_pos_iff.mpr hx)).trans_le
      (weightedCoefficientScale_lower w (fun j => (hw j).le) (fun j => g j x) i)
  have hMdom : ∀ᵐ x ∂μ, max 0 (-Real.log (M x)) ≤
      logCutoffGap 1 (g i x) + max 0 (-Real.log (Real.sqrt (w i))) := by
    filter_upwards [hgi, hMpos] with x hx hMx
    exact negativeLogScale_domination hMx (Real.sqrt_pos.mpr (hw i)) hx
      (weightedCoefficientScale_lower w (fun j => (hw j).le) (fun j => g j x) i)
  have hMi : Integrable (fun x => max 0 (-Real.log (M x))) μ :=
    ((integrable_logCutoffGap_of_log_integrable (hg i) hlog).add (integrable_const _)).mono_nonneg
      ((measurable_const.max (hMm.log.neg)).aestronglyMeasurable)
      (ae_of_all μ (fun _ => le_max_left _ _)) hMdom
  have hs : ∀ᵐ x ∂μ, 0 < M x ∧ HasPowerSmallBall ν
      (fun y => F (x, y) / (M x : ℂ)) C a := by
    filter_upwards [hMpos] with x hx
    exact ⟨hx, hSB (fun j => g j x) hx⟩
  refine ⟨?_, fiber_smallBall_log_norm_integrable μ ν hFm hFL hMi hC ha hs⟩
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hFm measurable_const).compl).mpr
  filter_upwards [hs] with x hx
  filter_upwards [hx.2.ae_ne_zero ha] with y hy
  intro hz
  exact hy (by simp [hz])

end EllipticLaw
