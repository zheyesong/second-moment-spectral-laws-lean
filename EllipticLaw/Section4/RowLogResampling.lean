module

public import EllipticLaw.Section4.FullScaleAffineRow
public import EllipticLaw.Appendix.LogResamplingMoments
public import EllipticLaw.Appendix.ShiftedInversePowerIntegral

/-! # The coefficient-uniform exponential moment of one row resampling -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem row_affine_log_resampling_power (L : CenteredUnitLaw) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ w : ℂ, HasPowerSmallBall L.law (fun z => z - w) B β) :
    ∃ q K : ℝ, 0 < q ∧ 0 < K ∧ ∀ {ι : Type} [Fintype ι] (b : ι → ℂ) (a : ℂ),
      Integrable (fun p => Real.exp (q * |Real.log ‖rowAffineForm b a p.1‖ - Real.log ‖rowAffineForm b a p.2‖|))
        ((rowMeasure L ι).prod (rowMeasure L ι)) ∧
      (∫ p, Real.exp (q * |Real.log ‖rowAffineForm b a p.1‖ - Real.log ‖rowAffineForm b a p.2‖|)
        ∂((rowMeasure L ι).prod (rowMeasure L ι))) ≤ K := by
  obtain ⟨C, α, hC, hα, hα1, hsmall⟩ := row_affine_fullScale_powerSmallBall L hB hβ hEntry
  let q := α / 4
  have hq : 0 < q := div_pos hα (by norm_num)
  refine ⟨q, C + 4, hq, by positivity, ?_⟩
  intro ι _ b a
  let μ := rowMeasure L ι
  let f := rowAffineForm b a
  let M := rowAffineScale b a
  have hm : Measurable f := rowAffineForm_measurable b a
  have hLp : MemLp f 2 μ := rowAffineForm_memLp L b a
  by_cases hM : 0 < M
  · have hSB := hsmall b a hM
    have hSf := hSB.comp_measurePreserving (hm.div_const (M : ℂ)) (measurePreserving_fst (μ := μ) (ν := μ))
    have hSg := hSB.comp_measurePreserving (hm.div_const (M : ℂ)) (measurePreserving_snd (μ := μ) (ν := μ))
    have hMf : (∫ p : (ι → ℂ) × (ι → ℂ), ‖f p.1‖ ^ 2 ∂(μ.prod μ)) ≤ 1 * M ^ 2 := by
      have he : (∫ p : (ι → ℂ) × (ι → ℂ), ‖f p.1‖ ^ 2 ∂(μ.prod μ)) = M ^ 2 := by
        calc
          _ = ∫ x, ‖f x‖ ^ 2 ∂μ := integral_comp_measurePreserving measurePreserving_fst (hm.norm.pow_const 2).aestronglyMeasurable
          _ = M ^ 2 := (rowAffineForm_secondMoment L b a).trans (rowAffineScale_square b a).symm
      simpa only [one_mul] using he.le
    have hMg : (∫ p : (ι → ℂ) × (ι → ℂ), ‖f p.2‖ ^ 2 ∂(μ.prod μ)) ≤ 1 * M ^ 2 := by
      have he : (∫ p : (ι → ℂ) × (ι → ℂ), ‖f p.2‖ ^ 2 ∂(μ.prod μ)) = M ^ 2 := by
        calc
          _ = ∫ x, ‖f x‖ ^ 2 ∂μ := integral_comp_measurePreserving measurePreserving_snd (hm.norm.pow_const 2).aestronglyMeasurable
          _ = M ^ 2 := (rowAffineForm_secondMoment L b a).trans (rowAffineScale_square b a).symm
      simpa only [one_mul] using he.le
    have hh := normalized_log_resampling_exponentialMoment_bound (μ.prod μ)
      (hm.comp measurable_fst) (hm.comp measurable_snd)
      (hLp.comp_measurePreserving measurePreserving_fst) (hLp.comp_measurePreserving measurePreserving_snd)
      hC.le hq (by dsimp [q]; linarith : 2 * q < α) (by dsimp [q]; linarith : q ≤ 1) hM hSf hSg hMf hMg
    have hexp : -α / (2 * q) = -2 := by dsimp [q]; field_simp <;> ring
    rw [hexp, integral_shifted_inverse_square, mul_one] at hh
    simp only [Function.comp_def, f, μ] at hh
    exact ⟨hh.1, by linarith [hh.2]⟩
  · have hzero : rowAffineScale b a = 0 := le_antisymm (le_of_not_gt hM) (rowAffineScale_nonneg b a)
    obtain ⟨ha, hb⟩ := rowAffineScale_zero_coefficients b a hzero
    have he : (fun p : (ι → ℂ) × (ι → ℂ) => Real.exp (q *
        |Real.log ‖rowAffineForm b a p.1‖ - Real.log ‖rowAffineForm b a p.2‖|)) = fun _ => 1 := by
      funext p
      simp [rowAffineForm, rowLinearForm, ha, hb]
    rw [he]
    refine ⟨integrable_const 1, ?_⟩
    simp only [integral_const, probReal_univ, one_smul]
    linarith

end EllipticLaw.Section4
