module

public import EllipticLaw.Appendix.StarLogResampling
public import EllipticLaw.Appendix.OwnedStarSampling

/-! # Actual matrix-star logarithmic resampling from the explicit A.3 input

The full-star power small-ball bound remains an explicit hypothesis. All
representation, zero-slice and uniform resampling steps are proved here.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ownedStar_log_resampling_of_smallBall (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (S : Profile (Fin n)) (i : Fin n) (z : ℂ)
      (x : IndependentStars P D n),
      Integrable (fun p => Real.exp ((1 / 192 : ℝ) *
        |Real.log ‖characteristicDeterminant (reciprocalMatrix P D S
          (assembleOwnedStars P D (Function.update x i p.1))) z‖ -
        Real.log ‖characteristicDeterminant (reciprocalMatrix P D S
          (assembleOwnedStars P D (Function.update x i p.2))) z‖|))
            ((starMeasure P D (Fin n)).prod (starMeasure P D (Fin n))) ∧
      (∫ p, Real.exp ((1 / 192 : ℝ) *
        |Real.log ‖characteristicDeterminant (reciprocalMatrix P D S
          (assembleOwnedStars P D (Function.update x i p.1))) z‖ -
        Real.log ‖characteristicDeterminant (reciprocalMatrix P D S
          (assembleOwnedStars P D (Function.update x i p.2))) z‖|)
            ∂(starMeasure P D (Fin n)).prod (starMeasure P D (Fin n))) ≤ K := by
  obtain ⟨K, hK, hb⟩ := star_log_resampling_of_smallBall P D
  refine ⟨K + A + 1, by linarith, ?_⟩
  intro n S i z x
  obtain ⟨c, hc⟩ := characteristicDeterminant_ownedStar_representation P D S i z
    (assembleOwnedStars P D x)
  have hrep (y : StarCoordinates P D (Fin n)) :
      characteristicDeterminant (reciprocalMatrix P D S
        (assembleOwnedStars P D (Function.update x i y))) z = starPolynomialEval P D c y := by
    rw [assembleOwnedStars_update]
    exact hc y
  simp_rw [hrep]
  by_cases hzero : c = 0
  · subst c
    simp only [starPolynomialEval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero,
      Real.log_zero, sub_self, abs_zero, mul_zero, Real.exp_zero]
    refine ⟨integrable_const 1, ?_⟩
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · have hh := hb (Fin n) c hzero A hA (hSB n c hzero)
    exact ⟨hh.1, hh.2.trans (by linarith)⟩

end EllipticLaw
