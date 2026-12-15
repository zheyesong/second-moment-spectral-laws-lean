module

public import EllipticLaw.Appendix.ExponentialAverageExpectation

/-! # A high-frequency gap from a bounded-density component -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exponentialAverage_expectation_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    {E : Set Ω} (hE : MeasurableSet E) {D : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (hD : (μ.restrict E).map Y ≤ (D : ℝ≥0∞) • volume.restrict (Set.Icc (-R) R))
    {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) (c : ℂ) (hc : ‖c‖ = 1)
    {t : ℝ} (ht : t ≠ 0) :
    (∫ ω, ‖unitCircleAverage m Q (c * Complex.exp ((t * Y ω : ℝ) * Complex.I))‖ ^ 2 ∂μ) ≤
      (D : ℝ) * (2 * R / m + 2 / ((Q : ℝ) * |t|)) + μ.real Eᶜ := by
  let H : ℝ → ℝ := fun y =>
    ‖unitCircleAverage m Q (c * Complex.exp ((t * y : ℝ) * Complex.I))‖ ^ 2
  have hH : Measurable H := by unfold H unitCircleAverage; fun_prop
  have hI := exponentialAverage_square_integrable μ Y hY hm Q c hc t
  have hvol : Integrable H (volume.restrict (Set.Icc (-R) R)) :=
    exponentialAverage_square_integrable _ id measurable_id hm Q c hc t
  have hscalar : Integrable H ((D : ℝ≥0∞) • volume.restrict (Set.Icc (-R) R)) := by
    exact hvol.smul_measure (by simp)
  have hIE : (∫ ω in E, H (Y ω) ∂μ) ≤
      (D : ℝ) * (2 * R / m + 2 / ((Q : ℝ) * |t|)) := by
    calc
      _ = ∫ y, H y ∂((μ.restrict E).map Y) :=
        (integral_map hY.aemeasurable hH.aestronglyMeasurable).symm
      _ ≤ ∫ y, H y ∂((D : ℝ≥0∞) • volume.restrict (Set.Icc (-R) R)) :=
        integral_mono_measure hD (ae_of_all _ fun y => sq_nonneg _) hscalar
      _ = (D : ℝ) * ∫ y in Set.Icc (-R) R, H y := by
        rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exponentialAverage_integral_square_bound hm hQ c hc ht hR) D.coe_nonneg
  have hIC : (∫ ω in Eᶜ, H (Y ω) ∂μ) ≤ μ.real Eᶜ := by
    calc
      _ ≤ ∫ _ω in Eᶜ, (1 : ℝ) ∂μ := by
        apply integral_mono hI.integrableOn (integrable_const 1)
        intro ω
        have hz : ‖c * Complex.exp ((t * Y ω : ℝ) * Complex.I)‖ = 1 := by
          rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hh := unitCircleAverage_norm_le hm Q _ hz
        dsimp [H]
        nlinarith [norm_nonneg (unitCircleAverage m Q (c * Complex.exp ((t * Y ω : ℝ) * Complex.I)))]
      _ = _ := by simp
  have hsplit := integral_add_compl hE hI
  change (∫ ω, H (Y ω) ∂μ) ≤ _
  rw [← hsplit]
  exact add_le_add hIE hIC

theorem highFrequency_gap_of_truncated_density {D : ℝ≥0} {R T : ℝ}
    (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
      (E : Set Ω), MeasurableSet E → μ.real Eᶜ ≤ 1 / 4 →
      (μ.restrict E).map Y ≤ (D : ℝ≥0∞) • volume.restrict (Set.Icc (-R) R) →
      ∀ t : ℝ, T ≤ |t| → ‖charFun (μ.map Y) t‖ ≤ Real.exp (-c) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 + 8 * (D : ℝ) * R)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 + 8 * (D : ℝ) / T)
  have hmR : (0 : ℝ) < m := by nlinarith [D.coe_nonneg]
  have hqR : (0 : ℝ) < Q := by
    have hx : 0 ≤ 8 * (D : ℝ) / T := by positivity
    linarith
  have hmN : 0 < m := by exact_mod_cast hmR
  have hqN : 0 < Q := by exact_mod_cast hqR
  let c : ℝ := 1 / (8 * (m * Q : ℕ) ^ 2)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro Ω _ μ _ Y hY E hE htail hd t ht
  have ht0 : t ≠ 0 := by intro he; rw [he, abs_zero] at ht; linarith
  obtain ⟨u, hu, hphase⟩ := Complex.exists_norm_eq_mul_self (charFun (μ.map Y) t)
  have hlo := exponentialAverage_expectation_lower μ Y hY hmN Q u hu t
  have hup := exponentialAverage_expectation_upper μ Y hY hE hR hd hmN hqN u hu ht0
  have h1 : (D : ℝ) * (2 * R / m) ≤ 1 / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hmR).mpr
    nlinarith
  have h2 : (D : ℝ) * (2 / ((Q : ℝ) * |t|)) ≤ 1 / 4 := by
    have hqt : 8 * (D : ℝ) ≤ (Q : ℝ) * |t| := by
      have hh := (div_lt_iff₀ hT).mp (show 8 * (D : ℝ) / T < Q by linarith)
      nlinarith [mul_le_mul_of_nonneg_left ht hqR.le]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hqR (abs_pos.mpr ht0))).mpr
    linarith
  have hp : (u * charFun (μ.map Y) t).re = ‖charFun (μ.map Y) t‖ := by
    have hh := congrArg Complex.re hphase
    simpa only [Complex.ofReal_re] using hh.symm
  rw [hp] at hlo
  have hgap : ‖charFun (μ.map Y) t‖ ≤ 1 - c := by
    dsimp [c]
    have hn : (0 : ℝ) < (m * Q : ℕ) ^ 2 := by positivity
    have hb : 1 / (8 * (m * Q : ℕ) ^ 2) ≤ 1 - ‖charFun (μ.map Y) t‖ := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (m * Q : ℕ) ^ 2)).mpr
      nlinarith [mul_add (D : ℝ) (2 * R / m) (2 / ((Q : ℝ) * |t|))]
    linarith
  exact hgap.trans (by linarith [Real.add_one_le_exp (-c)])

end EllipticLaw
