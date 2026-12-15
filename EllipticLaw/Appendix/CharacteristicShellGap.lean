module

public import EllipticLaw.Appendix.FourierDoubleAverage

/-! # A small-frequency characteristic-function gap from a nontrivial shell -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realDifferenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun p : ℝ × ℝ => p.1 - p.2)

instance realDifferenceLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (realDifferenceLaw μ) := by
  unfold realDifferenceLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem charFun_realDifferenceLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (realDifferenceLaw μ) t = (‖charFun μ t‖ ^ 2 : ℝ) := by
  have hi : IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => -p.2) (μ.prod μ) := by
    exact (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp
      measurable_id measurable_neg
  have hh := congrFun (hi.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)) t
  have hneg : (μ.prod μ).map (fun p : ℝ × ℝ => -p.2) = μ.map Neg.neg := by
    rw [show (fun p : ℝ × ℝ => -p.2) = Neg.neg ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) measurable_snd, measurePreserving_snd.map_eq]
  have hc : charFun (μ.map Neg.neg) t = conj (charFun μ t) := by
    have h := charFun_map_smul (μ := μ) (-1 : ℝ) t
    have hh : charFun (μ.map Neg.neg) t = charFun μ (-t) := by simpa only [neg_one_smul] using h
    exact hh.trans (charFun_neg t)
  simpa only [realDifferenceLaw, sub_eq_add_neg, measurePreserving_fst.map_eq,
    hneg, hc, Pi.mul_apply, Complex.mul_conj', ← Complex.ofReal_pow] using hh

theorem charFun_real_part (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hi : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I)) μ := by
    simpa only [Complex.ofReal_mul] using integrable_real_exp_char μ t
  have hh := (integral_re hi).symm
  simpa only [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] using! hh

theorem integrable_one_sub_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x => 1 - Real.cos (t * x)) μ := by
  have hc : Integrable (fun x : ℝ => Real.cos (t * x)) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t*x)
  exact (integrable_const 1).sub hc

theorem cosine_gap_from_shell (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ R t : ℝ} (hδ : 0 ≤ δ) (ht : |t| * R ≤ Real.pi) :
    (2 / Real.pi ^ 2 * t ^ 2 * δ ^ 2) * μ.real {x | δ ≤ |x| ∧ |x| ≤ R} ≤
      1 - (charFun μ t).re := by
  let E : Set ℝ := {x | δ ≤ |x| ∧ |x| ≤ R}
  have hE : MeasurableSet E := by dsimp [E]; measurability
  have hI := integrable_one_sub_cos μ t
  have hs : (2 / Real.pi ^ 2 * t ^ 2 * δ ^ 2) * μ.real E ≤
      ∫ x in E, 1 - Real.cos (t*x) ∂μ := by
    apply setIntegral_ge_of_const_le_real hE (measure_ne_top _ _) _ hI.integrableOn
    intro x hx
    have htx : |t*x| ≤ Real.pi := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg t)).trans ht
    have hc := Real.cos_le_one_sub_mul_cos_sq htx
    have hsq : δ ^ 2 ≤ x ^ 2 := by
      have hh := mul_self_le_mul_self hδ hx.1
      simpa only [sq_abs, ← sq] using hh
    have hp : 0 ≤ 2 / Real.pi ^ 2 * t ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hp]
  have hg := setIntegral_le_integral (s := E) hI (ae_of_all _ fun x => sub_nonneg.mpr (Real.cos_le_one _))
  have he : (∫ x, 1 - Real.cos (t*x) ∂μ) = 1 - (charFun μ t).re := by
    have hc : Integrable (fun x : ℝ => Real.cos (t*x)) μ := by
      apply Integrable.of_bound (by fun_prop) 1
      exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t*x)
    rw [integral_sub (integrable_const 1) hc, integral_const, charFun_real_part]
    simp
  exact hs.trans (hg.trans_eq he)

theorem norm_le_gaussian_of_square_gap {z : ℂ} {k t : ℝ}
    (h : k * t ^ 2 ≤ 1 - ‖z‖ ^ 2) :
    ‖z‖ ≤ Real.exp (-(k / 2) * t ^ 2) := by
  have he := Real.add_one_le_exp (-k * t ^ 2)
  have hsq : Real.exp (-(k / 2) * t ^ 2) ^ 2 = Real.exp (-k * t ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos (-(k / 2) * t ^ 2)
  nlinarith [norm_nonneg z]

theorem charFun_gaussian_bound_of_difference_shell (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ R p t : ℝ} (hδ : 0 ≤ δ) (ht : |t| * R ≤ Real.pi)
    (hp : p ≤ (realDifferenceLaw μ).real {x | δ ≤ |x| ∧ |x| ≤ R}) :
    ‖charFun μ t‖ ≤ Real.exp (-(p * δ ^ 2 / Real.pi ^ 2) * t ^ 2) := by
  have hg := cosine_gap_from_shell (realDifferenceLaw μ) hδ ht
  rw [charFun_realDifferenceLaw, Complex.ofReal_re] at hg
  have hmul := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 2 / Real.pi ^ 2 * t ^ 2 * δ ^ 2 by positivity)
  have hgap : (2 * p * δ ^ 2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
    calc
      _ = (2 / Real.pi ^ 2 * t ^ 2 * δ ^ 2) * p := by ring
      _ ≤ _ := hmul.trans hg
  have hh := norm_le_gaussian_of_square_gap hgap
  convert hh using 1 <;> congr 1 <;> ring

end EllipticLaw
