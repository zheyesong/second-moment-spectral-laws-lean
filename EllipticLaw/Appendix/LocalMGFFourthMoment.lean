module

public import EllipticLaw.Appendix.BernsteinFromLocalMGF
public import EllipticLaw.Appendix.SubgaussianFourthMoment

/-! # The fourth-moment part of the Bernstein concentration argument -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem fourthMoment_from_two_mgf_values {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : Ω → ℝ} (hY : Measurable Y) {t : ℝ} (ht : t ≠ 0)
    (hplus : Integrable (fun x => Real.exp (t * Y x)) μ)
    (hminus : Integrable (fun x => Real.exp (-t * Y x)) μ) :
    Integrable (fun x => Y x ^ 4) μ ∧
      t ^ 4 * (∫ x, Y x ^ 4 ∂μ) ≤ 24 * (mgf Y μ t + mgf Y μ (-t)) := by
  have hiR : Integrable (fun x => 24 * (Real.exp (t * Y x) + Real.exp (-(t * Y x)))) μ := by
    simpa only [neg_mul] using! (hplus.add hminus).const_mul 24
  have hiT : Integrable (fun x => (t * Y x) ^ 4) μ :=
    hiR.mono_nonneg ((hY.const_mul t).pow_const 4).aestronglyMeasurable
      (ae_of_all μ (fun x => by positivity))
      (ae_of_all μ (fun x => fourth_power_le_exponentials (t * Y x)))
  have hiY : Integrable (fun x => Y x ^ 4) μ := by
    have he : (fun x => Y x ^ 4) = (fun x => (t ^ 4)⁻¹ * (t * Y x) ^ 4) := by
      funext x
      rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 ht), one_mul]
    rw [he]
    exact hiT.const_mul _
  refine ⟨hiY, ?_⟩
  have hh := integral_mono hiT hiR (fun x => fourth_power_le_exponentials (t * Y x))
  simp_rw [mul_pow] at hh
  rw [integral_const_mul, integral_const_mul, integral_add] at hh
  · simpa only [mgf, neg_mul] using! hh
  · exact hplus
  · simpa only [neg_mul] using! hminus

theorem fourthMoment_bound_of_local_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : Ω → ℝ} (hY : Measurable Y) {v b : ℝ}
    (hv : 0 ≤ v) (hb : 0 < b)
    (hmgf : ∀ t : ℝ, |t| ≤ b →
      Integrable (fun x => Real.exp (t * Y x)) μ ∧ mgf Y μ t ≤ Real.exp (v * t ^ 2)) :
    Integrable (fun x => Y x ^ 4) μ ∧
      (∫ x, Y x ^ 4 ∂μ) ≤ 48 * Real.exp 1 * (v + b⁻¹ ^ 2) ^ 2 := by
  let V : ℝ := v + b⁻¹ ^ 2
  have hV : 0 < V := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos (inv_pos.mpr hb))
  let t : ℝ := (Real.sqrt V)⁻¹
  have hroot : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have ht : 0 < t := inv_pos.mpr hroot
  have hbi : b⁻¹ ≤ Real.sqrt V := (Real.le_sqrt (inv_nonneg.mpr hb.le) hV.le).mpr
    (by dsimp [V]; linarith)
  have htb : t ≤ b := by
    dsimp only [t]
    rw [← one_div]
    apply (div_le_iff₀ hroot).mpr
    have hh := mul_le_mul_of_nonneg_left hbi hb.le
    rw [mul_inv_cancel₀ hb.ne'] at hh
    simpa only [mul_comm] using! hh
  have hnorm : t ^ 2 * V = 1 := by
    dsimp only [t]
    calc (Real.sqrt V)⁻¹ ^ 2 * V = (Real.sqrt V)⁻¹ ^ 2 * (Real.sqrt V) ^ 2 := by rw [Real.sq_sqrt hV.le]
         _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hroot.ne']; norm_num
  have hvt : v * t ^ 2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (show v ≤ V by dsimp [V]; linarith [sq_nonneg (b⁻¹)]) (sq_nonneg t)
    nlinarith
  have hp := hmgf t (by simpa only [abs_of_pos ht] using htb)
  have hm := hmgf (-t) (by simpa only [abs_neg, abs_of_pos ht] using htb)
  have hh := fourthMoment_from_two_mgf_values μ hY ht.ne' hp.1 hm.1
  refine ⟨hh.1, ?_⟩
  have hp' : mgf Y μ t ≤ Real.exp 1 := hp.2.trans (Real.exp_le_exp.mpr hvt)
  have hm' : mgf Y μ (-t) ≤ Real.exp 1 := hm.2.trans (Real.exp_le_exp.mpr (by simpa only [neg_sq] using hvt))
  have hscaled : t ^ 4 * (∫ x, Y x ^ 4 ∂μ) ≤ 48 * Real.exp 1 := by linarith [hh.2]
  have hnorm4 : t ^ 4 * V ^ 2 = 1 := by
    calc t ^ 4 * V ^ 2 = (t ^ 2 * V) ^ 2 := by ring
         _ = 1 := by rw [hnorm]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hscaled (sq_nonneg V)
  calc (∫ x, Y x ^ 4 ∂μ) = (t ^ 4 * V ^ 2) * (∫ x, Y x ^ 4 ∂μ) := by rw [hnorm4, one_mul]
       _ = (t ^ 4 * (∫ x, Y x ^ 4 ∂μ)) * V ^ 2 := by ring
       _ ≤ _ := hmul

end EllipticLaw
