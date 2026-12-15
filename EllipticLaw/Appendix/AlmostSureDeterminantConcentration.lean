module

public import EllipticLaw.Appendix.DeterminantConcentration
public import EllipticLaw.Appendix.SummableMomentConvergence

/-! # Almost-sure determinant concentration under arbitrary dimension couplings

Only the canonical matrix marginal laws are fixed. Matrices of different sizes
may have arbitrary dependence. The uniform full-star small-ball estimate is
the explicit remaining A.3 input.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem log_characteristicDeterminant_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) : Measurable (fun A : Matrix ι ι ℂ => Real.log ‖characteristicDeterminant A z‖) := by
  have hc : Continuous (fun A : Matrix ι ι ℂ => characteristicDeterminant A z) :=
    (continuous_const.sub continuous_id).matrix_det
  exact hc.measurable.norm.log

theorem normalizedLogDet_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) : Measurable (fun A : Matrix ι ι ℂ => normalizedLogDet A z) :=
  (log_characteristicDeterminant_measurable z).div_const _

theorem ae_determinant_fluctuation_zero_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D a ω / (starPaperM P D a : ℂ)) A (1 / 48))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1))) (z : ℂ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => normalizedLogDet (X n ω) z -
      ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1))
        atTop (nhds 0) := by
  obtain ⟨c, C, hc, hC, hb⟩ := determinant_concentration_of_star_smallBall P D A hA hSB
  let F : ℕ → Ω → ℝ := fun n ω => Real.log ‖characteristicDeterminant (X n ω) z‖
  have hd (n : ℕ) : IdentDistrib (F n)
      (fun x => Real.log ‖characteristicDeterminant (reciprocalMatrix P D (S n) x) z‖)
      μ (sampleMeasure P D (n + 1)) := by
    have hx : IdentDistrib (X n) (reciprocalMatrix P D (S n)) μ (sampleMeasure P D (n + 1)) :=
      ⟨(hX n).aemeasurable, (reciprocalMatrix_continuous P D (S n)).measurable.aemeasurable, hlaw n⟩
    exact hx.comp (log_characteristicDeterminant_measurable z)
  have h4 (n : ℕ) : Integrable (fun ω => (F n ω - ∫ x, F n x ∂μ) ^ 4) μ ∧
      (∫ ω, (F n ω - ∫ x, F n x ∂μ) ^ 4 ∂μ) ≤ C * (n + 1 : ℝ) ^ 2 := by
    have hh := hb (n + 1) (by omega) (S n) (hsym n) z
    have hmean := (hd n).integral_eq
    have hm : Measurable (fun y : ℝ => (y - ∫ x, F n x ∂μ) ^ 4) :=
      (measurable_id.sub measurable_const).pow_const 4
    have hdist := (hd n).comp hm
    dsimp only [Function.comp_def] at hdist
    rw [hmean] at hdist
    constructor
    · simpa only [← hmean] using! hdist.integrable_iff.mpr hh.2.1
    · have he := hdist.integral_eq.trans_le hh.2.2
      simpa only [Nat.cast_add, Nat.cast_one, ← hmean] using! he
  have hh := ae_normalized_fluctuation_zero_of_fourth_moment_bound μ F C
    (fun n => (h4 n).1) (fun n => (h4 n).2)
  have heq (n : ℕ) (ω : Ω) : normalizedLogDet (X n ω) z -
      (∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1)) =
        (F n ω - ∫ x, F n x ∂μ) / (n + 1 : ℝ) := by
    simp only [normalizedLogDet, Fintype.card_fin, integral_div, Nat.cast_add, Nat.cast_one]
    rw [← (hd n).integral_eq]
    exact (sub_div _ _ _).symm
  simp_rw [heq]
  exact hh

end EllipticLaw
