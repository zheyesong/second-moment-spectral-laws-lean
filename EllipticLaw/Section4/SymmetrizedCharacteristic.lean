module

public import EllipticLaw.Section4.EntryLaw
public import EllipticLaw.Appendix.CharacteristicShellGap

/-! # Characteristic-function gaps from truncated symmetrized variance -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω]

theorem realDifferenceLaw_map (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : Measurable Y) :
    realDifferenceLaw (μ.map Y) = (μ.prod μ).map (fun p : Ω × Ω => Y p.1 - Y p.2) := by
  unfold realDifferenceLaw
  rw [Measure.map_prod_map μ μ hY hY, Measure.map_map (by fun_prop) (hY.prodMap hY)]
  rfl

theorem charFun_norm_sq_symmetrized (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : Measurable Y) (t : ℝ) :
    ‖charFun (μ.map Y) t‖ ^ 2 = ∫ p : Ω × Ω, Real.cos (t * (Y p.1 - Y p.2)) ∂(μ.prod μ) := by
  letI : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hh := congrArg Complex.re (charFun_realDifferenceLaw (μ.map Y) t)
  rw [charFun_real_part, realDifferenceLaw_map μ Y hY,
    integral_map (by fun_prop) (by fun_prop)] at hh
  simpa only [Complex.ofReal_re] using hh.symm

def truncatedDifferenceEnergy (μ : Measure Ω) (Y : Ω → ℝ) (E : Set (Ω × Ω)) : ℝ :=
  ∫ p in E, (Y p.1 - Y p.2) ^ 2 ∂(μ.prod μ)

theorem truncatedDifferenceEnergy_nonneg (μ : Measure Ω) (Y : Ω → ℝ) (E : Set (Ω × Ω)) :
    0 ≤ truncatedDifferenceEnergy μ Y E := integral_nonneg (fun _ => sq_nonneg _)

theorem truncatedDifferenceEnergy_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ p ∈ E, |Y p.1 - Y p.2| ≤ R) :
    IntegrableOn (fun p : Ω × Ω => (Y p.1 - Y p.2) ^ 2) E (μ.prod μ) := by
  apply Integrable.of_bound (by fun_prop) (R ^ 2)
  filter_upwards [ae_restrict_mem hE] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hh := hb p hp
  nlinarith [sq_abs (Y p.1 - Y p.2), abs_nonneg (Y p.1 - Y p.2)]

theorem truncated_difference_charFun_gaussian (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    {R t : ℝ} (hR : 0 ≤ R) (hb : ∀ p ∈ E, |Y p.1 - Y p.2| ≤ R) (ht : |t| * R ≤ Real.pi) :
    ‖charFun (μ.map Y) t‖ ≤ Real.exp (-(truncatedDifferenceEnergy μ Y E / Real.pi ^ 2) * t ^ 2) := by
  have hsq := truncatedDifferenceEnergy_integrable μ Y hY E hE hR hb
  have hcos : Integrable (fun p : Ω × Ω => Real.cos (t * (Y p.1 - Y p.2))) (μ.prod μ) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t * (Y p.1 - Y p.2))
  have hI : Integrable (fun p : Ω × Ω => 1 - Real.cos (t * (Y p.1 - Y p.2))) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).sub hcos
  have he : (∫ p : Ω × Ω, 1 - Real.cos (t * (Y p.1 - Y p.2)) ∂(μ.prod μ)) =
      1 - ‖charFun (μ.map Y) t‖ ^ 2 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hcos, integral_const,
      ← charFun_norm_sq_symmetrized μ Y hY t]
    simp only [probReal_univ, one_smul]
  have hlocal : ((2 / Real.pi ^ 2) * t ^ 2) * truncatedDifferenceEnergy μ Y E ≤
      ∫ p in E, 1 - Real.cos (t * (Y p.1 - Y p.2)) ∂(μ.prod μ) := by
    change ((2 / Real.pi ^ 2) * t ^ 2) * (∫ p in E, (Y p.1 - Y p.2) ^ 2 ∂(μ.prod μ)) ≤ _
    rw [← integral_const_mul]
    apply integral_mono_ae (hsq.const_mul _) hI.integrableOn
    filter_upwards [ae_restrict_mem hE] with p hp
    have harg : |t * (Y p.1 - Y p.2)| ≤ Real.pi := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb p hp) (abs_nonneg t)).trans ht
    have hh := Real.cos_le_one_sub_mul_cos_sq harg
    change (2 / Real.pi ^ 2) * t ^ 2 * (Y p.1 - Y p.2) ^ 2 ≤ 1 - Real.cos (t * (Y p.1 - Y p.2))
    nlinarith
  have htotal := setIntegral_le_integral (s := E) hI
    (Filter.Eventually.of_forall (fun p => sub_nonneg.mpr (Real.cos_le_one (t * (Y p.1 - Y p.2)))))
  rw [he] at htotal
  have hgap : (2 * truncatedDifferenceEnergy μ Y E / Real.pi ^ 2) * t ^ 2 ≤ 1 - ‖charFun (μ.map Y) t‖ ^ 2 := by
    calc
      _ = ((2 / Real.pi ^ 2) * t ^ 2) * truncatedDifferenceEnergy μ Y E := by ring
      _ ≤ _ := hlocal.trans htotal
  convert norm_le_gaussian_of_square_gap hgap using 1 <;> congr 1 <;> ring

end EllipticLaw.Section4
