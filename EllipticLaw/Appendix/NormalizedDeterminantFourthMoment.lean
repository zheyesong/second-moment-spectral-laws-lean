module

public import EllipticLaw.Appendix.AlmostSureDeterminantConcentration

/-! # Uniform normalized fourth moments under arbitrary matrix marginal couplings -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem centered_fourth_moment_normalization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℝ) {C N : ℝ} (hN : 0 < N)
    (hi : Integrable (fun x => (F x - ∫ y, F y ∂μ) ^ 4) μ)
    (hb : (∫ x, (F x - ∫ y, F y ∂μ) ^ 4 ∂μ) ≤ C * N ^ 2) :
    Integrable (fun x => (F x / N - ∫ y, F y / N ∂μ) ^ 4) μ ∧
      (∫ x, (F x / N - ∫ y, F y / N ∂μ) ^ 4 ∂μ) ≤ C / N ^ 2 := by
  have he (x : Ω) : (F x / N - ∫ y, F y / N ∂μ) ^ 4 =
      (F x - ∫ y, F y ∂μ) ^ 4 / N ^ 4 := by
    rw [integral_div, ← sub_div, div_pow]
  simp_rw [he]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  calc
    _ ≤ (C * N ^ 2) / N ^ 4 := div_le_div_of_nonneg_right hb (by positivity)
    _ = C / N ^ 2 := by field_simp

theorem determinant_normalized_fourth_moment_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)),
      (∀ i j, S i j = S j i) → ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin n) (Fin n) ℂ),
      Measurable X → Measure.map X μ =
        Measure.map (reciprocalMatrix P D S) (sampleMeasure P D n) → ∀ z : ℂ,
      let m := ∫ x, normalizedLogDet (reciprocalMatrix P D S x) z ∂sampleMeasure P D n
      Integrable (fun w => (normalizedLogDet (X w) z - m) ^ 4) μ ∧
        (∫ w, (normalizedLogDet (X w) z - m) ^ 4 ∂μ) ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, hb⟩ := determinant_concentration_of_star_smallBall P D A hA hSB
  refine ⟨C, hC, ?_⟩
  intro n hn S hsym Ω _ μ _ X hX hlaw z m
  have hh := hb n hn S hsym z
  let F := fun x => Real.log ‖characteristicDeterminant (reciprocalMatrix P D S x) z‖
  have hcan := centered_fourth_moment_normalization (sampleMeasure P D n) F
    (by exact_mod_cast hn : (0 : ℝ) < n) hh.2.1 hh.2.2
  have hiCan : Integrable (fun x => (normalizedLogDet (reciprocalMatrix P D S x) z - m) ^ 4)
      (sampleMeasure P D n) := by
    simpa only [m, F, normalizedLogDet, Fintype.card_fin] using! hcan.1
  have hCanBound : (∫ x, (normalizedLogDet (reciprocalMatrix P D S x) z - m) ^ 4
      ∂sampleMeasure P D n) ≤ C / (n : ℝ) ^ 2 := by
    simpa only [m, F, normalizedLogDet, Fintype.card_fin] using! hcan.2
  have hdist : IdentDistrib X (reciprocalMatrix P D S) μ (sampleMeasure P D n) :=
    ⟨hX.aemeasurable, (reciprocalMatrix_continuous P D S).measurable.aemeasurable, hlaw⟩
  have htest : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => (normalizedLogDet M z - m) ^ 4) :=
    ((normalizedLogDet_measurable z).sub measurable_const).pow_const 4
  have hd := hdist.comp htest
  exact ⟨hd.integrable_iff.mpr hiCan, hd.integral_eq.trans_le hCanBound⟩

end EllipticLaw
