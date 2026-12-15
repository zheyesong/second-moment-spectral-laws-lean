module

public import EllipticLaw.Appendix.PositiveBoundedIntegrals

/-! # Nonnegative mutual entropy for a bounded positive density on two independent spaces -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem entropy_two_marginals {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {δ B : ℝ} (hδ : 0 < δ)
    (hlo : ∀ p, δ ≤ G p) (hhi : ∀ p, G p ≤ B) :
    (∫ p, G p * Real.log (G p) ∂μ.prod ν) +
        (∫ p, G p ∂μ.prod ν) * Real.log (∫ p, G p ∂μ.prod ν) ≥
      (∫ x, (∫ y, G (x, y) ∂ν) * Real.log (∫ y, G (x, y) ∂ν) ∂μ) +
        ∫ y, (∫ x, G (x, y) ∂μ) * Real.log (∫ x, G (x, y) ∂μ) ∂ν := by
  let r : Ω → ℝ := fun x => ∫ y, G (x, y) ∂ν
  let c : Ξ → ℝ := fun y => ∫ x, G (x, y) ∂μ
  let m := ∫ p, G p ∂μ.prod ν
  have hgi := (positive_bounded_integrable (μ.prod ν) hG hδ hlo hhi).1
  have hgl := (positive_bounded_integrable (μ.prod ν) hG hδ hlo hhi).2.2
  have hr : Measurable r := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable c := hG.stronglyMeasurable.integral_prod_left'.measurable
  have hrange : ∀ x, δ ≤ r x ∧ r x ≤ B := by
    intro x
    exact positive_bounded_integral_range ν (hG.comp (by fun_prop)) hδ (fun y => hlo (x, y)) (fun y => hhi (x, y))
  have hcrange : ∀ y, δ ≤ c y ∧ c y ≤ B := by
    intro y
    exact positive_bounded_integral_range μ (hG.comp (by fun_prop)) hδ (fun x => hlo (x, y)) (fun x => hhi (x, y))
  have hmrange := positive_bounded_integral_range (μ.prod ν) hG hδ hlo hhi
  have hmp : 0 < m := hδ.trans_le hmrange.1
  have hrp : ∀ x, 0 < r x := fun x => hδ.trans_le (hrange x).1
  have hcp : ∀ y, 0 < c y := fun y => hδ.trans_le (hcrange y).1
  have hri := (positive_bounded_integrable μ hr hδ (fun x => (hrange x).1) (fun x => (hrange x).2)).1
  have hci := (positive_bounded_integrable ν hc hδ (fun y => (hcrange y).1) (fun y => (hcrange y).2)).1
  have hlogMult : ∀ H : Ω × Ξ → ℝ, Measurable H → (∀ p, δ ≤ H p) → (∀ p, H p ≤ B) →
      Integrable (fun p => G p * Real.log (H p)) (μ.prod ν) := by
    intro H hH hHl hHh
    apply bounded_measurable_real_integrable (μ.prod ν) (hG.mul hH.log)
    intro p
    change |G p * Real.log (H p)| ≤ B * (|Real.log δ| + |Real.log B|)
    rw [abs_mul, abs_of_pos (hδ.trans_le (hlo p))]
    exact mul_le_mul (hhi p) (positive_range_log_bound hδ (hHl p) (hHh p))
      (abs_nonneg _) (by linarith [hlo p, hhi p])
  let q1 : Ω × Ξ → ℝ := fun p => G p * Real.log (G p)
  let q2 : Ω × Ξ → ℝ := fun p => G p * Real.log (r p.1)
  let q3 : Ω × Ξ → ℝ := fun p => G p * Real.log (c p.2)
  let q4 : Ω × Ξ → ℝ := fun p => G p * Real.log m
  let q5 : Ω × Ξ → ℝ := fun p => r p.1 * c p.2 / m
  let R := q1 - q2 - q3 + q4 - G + q5
  have hq2 : Integrable q2 (μ.prod ν) := hlogMult (fun p => r p.1) (hr.comp measurable_fst)
    (fun p => (hrange p.1).1) (fun p => (hrange p.1).2)
  have hq3 : Integrable q3 (μ.prod ν) := hlogMult (fun p => c p.2) (hc.comp measurable_snd)
    (fun p => (hcrange p.2).1) (fun p => (hcrange p.2).2)
  have hq4 : Integrable q4 (μ.prod ν) := hgi.mul_const (Real.log m)
  have hq5 : Integrable q5 (μ.prod ν) := (hri.mul_prod hci).div_const m
  have hRn : ∀ p, 0 ≤ R p := by
    intro p
    have ha : 0 < r p.1 * c p.2 / m := div_pos (mul_pos (hrp _) (hcp _)) hmp
    have he : R p = entropyGap (G p) (r p.1 * c p.2 / m) := by
      rw [entropyGap_log_identity ha, Real.log_div (mul_ne_zero (hrp _).ne' (hcp _).ne') hmp.ne',
        Real.log_mul (hrp _).ne' (hcp _).ne']
      dsimp only [R, q1, q2, q3, q4, q5, Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact entropyGap_nonneg (hδ.trans_le (hlo p)).le ha
  have hRnonneg : 0 ≤ ∫ p, R p ∂μ.prod ν := integral_nonneg hRn
  have hqr : (∫ p, q2 p ∂μ.prod ν) = ∫ x, r x * Real.log (r x) ∂μ := by
    rw [integral_prod q2 hq2]
    apply integral_congr_ae (ae_of_all μ _)
    intro x
    dsimp only [q2]
    rw [integral_mul_const]
  have hqc : (∫ p, q3 p ∂μ.prod ν) = ∫ y, c y * Real.log (c y) ∂ν := by
    rw [integral_prod_symm q3 hq3]
    apply integral_congr_ae (ae_of_all ν _)
    intro y
    dsimp only [q3]
    rw [integral_mul_const]
  have hrm : (∫ x, r x ∂μ) = m := (integral_prod G hgi).symm
  have hcm : (∫ y, c y ∂ν) = m := (integral_prod_symm G hgi).symm
  have hqa : (∫ p, q5 p ∂μ.prod ν) = m := by
    dsimp only [q5]
    rw [integral_div, integral_prod_mul, hrm, hcm]
    exact mul_div_cancel_right₀ m hmp.ne'
  have hqmean : (∫ p, q4 p ∂μ.prod ν) = m * Real.log m := integral_mul_const (Real.log m) G
  dsimp only [R] at hRnonneg
  rw [integral_add' ((((hgl.sub hq2).sub hq3).add hq4).sub hgi) hq5,
    integral_sub' (((hgl.sub hq2).sub hq3).add hq4) hgi,
    integral_add' ((hgl.sub hq2).sub hq3) hq4,
    integral_sub' (hgl.sub hq2) hq3, integral_sub' hgl hq2,
    hqr, hqc, hqa, hqmean] at hRnonneg
  change (∫ p, q1 p ∂μ.prod ν) + m * Real.log m ≥
    (∫ x, r x * Real.log (r x) ∂μ) + (∫ y, c y * Real.log (c y) ∂ν)
  change 0 ≤ (∫ p, q1 p ∂μ.prod ν) - (∫ x, r x * Real.log (r x) ∂μ) -
    (∫ y, c y * Real.log (c y) ∂ν) + m * Real.log m - m + m at hRnonneg
  linarith

end EllipticLaw
